/-
Bands swept out by pieces along a system of framed curves.
-/
import Canon.Bridge.Proofs.Skein.Marked.Pieces
import Canon.Bridge.Proofs.Skein.Marked.EndLevel
import Canon.Bridge.Proofs.Skein.Marked.Flatten
import Canon.Lemmas.Skein.StripExtension
import Canon.Lemmas.Skein.RibbonSurgery.RectExtension

/-!
# Bands swept out by pieces

When framed curves of a marked surface run on pieces, the directed sections over them form good
bands of a link with the curves as axis; the link consists of the allowed sections whose middle
points are on the curves.

## Main results

* `Skein.MarkedBridge.RunsOnPieces.exists_hasMFDerivWithinAt`: the strip of directed sections.
* `Skein.MarkedBridge.exists_isGoodParam_of_pieces`: the bands, with axis and points.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {K : Type*} {q : K → ℝ × ℝ → F × ℝ} {D : K → Set ℝ} {Q : Set ℝ}
  {γ γ' : ℝ → FramedPoint F} {B : Set F}

/-- The strip of directed sections over a curve. -/
def sweptStrip (o : ManifoldOrientation (𝓡∂ 2) F) (q : K → ℝ × ℝ → F × ℝ) (D : K → Set ℝ)
    (Q : Set ℝ) (γ : ℝ → FramedPoint F) (p : ℝ × ℝ) : F × ℝ :=
  sectionPoint o q D (γ p.1) (velOn Q γ p.1) p.2

variable {o : ManifoldOrientation (𝓡∂ 2) F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem uniqueDiffOn_strip (hQ : Q = univ ∨ Q = Icc 0 1) :
    UniqueDiffOn ℝ (Q ×ˢ Icc (-1 : ℝ) 1) := by
  rcases hQ with rfl | rfl
  · exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))
  · exact uniqueDiffOn_rect

/-- **The strip at a point**: it is smooth, and it is one piece in new parameters. -/
theorem RunsOnPieces.exists_hasMFDerivWithinAt [T2Space F] (h : RunsOnPieces q D Q γ)
    (hq : IsPieceFamily q D) {v s : ℝ} (hv : v ∈ Q) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∃ k, ∃ z ∈ D k, ∃ d ε : ℝ, d ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      q k (z, 0) = (γ v).proj ∧ velOn Q γ v = d • bandVel (q k) (z, 0) ∧
      sweptStrip o q D Q γ (v, s) = q k (z, ε * s) ∧
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (sweptStrip o q D Q γ)
        (Q ×ˢ Icc (-1) 1) (v, s) ∧
      ∀ w : ℝ × ℝ, (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (sweptStrip o q D Q γ)
        (Q ×ˢ Icc (-1) 1) (v, s) w : Vec3) =
          (w.1 * d) • bandVel (q k) (z, ε * s) + (ε * w.2) • bandAcross (q k) (z, ε * s) := by
  obtain ⟨k, δ, hδ, ε, x, hε, hx, hchart⟩ := h.exists_chart (o := o) hq hv
  set J := Q ∩ Icc (v - δ) (v + δ) with hJ
  have hvJ : v ∈ J := ⟨hv, by linarith, by linarith⟩
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (x p.1, ε * p.2) with hA
  have hAm : MapsTo A (J ×ˢ Icc (-1) 1) bandRect := fun p hp =>
    ⟨hq.subset k (hchart p.1 hp.1).1, sign_mul_mem_Icc hε hp.2⟩
  have hAs : ContDiffOn ℝ ∞ A (J ×ˢ Icc (-1) 1) :=
    (hx.comp contDiff_fst.contDiffOn fun p hp => hp.1).prodMk
      (contDiff_const.mul contDiff_snd).contDiffOn
  have hloc : sweptStrip o q D Q γ =ᶠ[𝓝[Q ×ˢ Icc (-1) 1] (v, s)] q k ∘ A := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds (Icc_mem_nhds (by linarith : v - δ < v) (by linarith : v < v + δ))
        univ_mem)] with p hp hp'
    exact (hchart p.1 ⟨hp.1, hp'.1⟩).2.2.2.2.2 p.2 hp.2
  have heq : sweptStrip o q D Q γ (v, s) = q k (x v, ε * s) :=
    (hchart v hvJ).2.2.2.2.2 s hs
  have hnb : J ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝[Q ×ˢ Icc (-1) 1] (v, s) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds (Icc_mem_nhds (by linarith : v - δ < v) (by linarith : v < v + δ))
        univ_mem)] with p hp hp'
    exact ⟨⟨hp.1, hp'.1⟩, hp.2⟩
  have hd : HasFDerivWithinAt A
      (((fderivWithin ℝ x J v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) (J ×ˢ Icc (-1) 1) (v, s) :=
    ((hx.differentiableOn (by simp) v hvJ).hasFDerivWithinAt.comp (v, s) hasFDerivWithinAt_fst
      fun p hp => hp.1).prodMk (hasFDerivWithinAt_snd.const_mul ε)
  have hq' := hq.smooth k _ (hAm (x := (v, s)) ⟨hvJ, hs⟩)
  have hcomp := (hq'.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp (v, s)
    hd.hasMFDerivWithinAt hAm
  refine ⟨k, x v, (hchart v hvJ).1, derivWithin x J v, ε, (hchart v hvJ).2.2.1, hε,
    (hchart v hvJ).2.1, (hchart v hvJ).2.2.2.1, heq, ?_, fun w => ?_⟩
  · exact ((hq'.comp (v, s) (hAs.contMDiffOn (v, s) ⟨hvJ, hs⟩) hAm).mono_of_mem_nhdsWithin hnb
      ).congr_of_eventuallyEq hloc heq
  · rw [((hcomp.mono_of_mem_nhdsWithin hnb).congr_of_eventuallyEq hloc heq).mfderivWithin
      ((uniqueDiffOn_strip h.dom) (v, s) ⟨hv, hs⟩).uniqueMDiffWithinAt]
    show (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (q k) bandRect (x v, ε * s)
      (fderivWithin ℝ x J v w.1, ε * w.2) : Vec3) = _
    rw [band_apply]
    congr 2
    show fderivWithin ℝ x J v w.1 = w.1 * fderivWithin ℝ x J v 1
    conv_lhs => rw [← mul_one w.1, ← smul_eq_mul, map_smul, smul_eq_mul]

/-- The middle of the strip is the curve. -/
theorem RunsOnPieces.sweptStrip_zero [T2Space F] (h : RunsOnPieces q D Q γ)
    (hq : IsPieceFamily q D) {v : ℝ} (hv : v ∈ Q) :
    sweptStrip o q D Q γ (v, 0) = (γ v).proj := by
  obtain ⟨k, z, -, d, ε, -, -, hz, -, he, -, -⟩ :=
    h.exists_hasMFDerivWithinAt (o := o) hq hv (s := 0) (by norm_num)
  rw [he, mul_zero, hz]

/-- The strip is smooth. -/
theorem RunsOnPieces.contMDiffOn_sweptStrip [T2Space F] (h : RunsOnPieces q D Q γ)
    (hq : IsPieceFamily q D) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (sweptStrip o q D Q γ) (Q ×ˢ Icc (-1) 1) :=
  fun p hp => by
    obtain ⟨k, z, -, d, ε, -, -, -, -, -, hc, -⟩ :=
      h.exists_hasMFDerivWithinAt (o := o) hq hp.1 hp.2
    exact hc

/-- The strip is immersed. -/
theorem RunsOnPieces.injective_mfderivWithin_sweptStrip [T2Space F] (h : RunsOnPieces q D Q γ)
    (hq : IsPieceFamily q D) {v s : ℝ} (hv : v ∈ Q) (hs : s ∈ Icc (-1 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (sweptStrip o q D Q γ)
      (Q ×ˢ Icc (-1) 1) (v, s)) := fun w w' hww => by
  obtain ⟨k, z, hz, d, ε, hd, hε, -, -, -, -, hD⟩ := h.exists_hasMFDerivWithinAt (o := o) hq hv hs
  replace hww := (hD w).symm.trans (hww.trans (hD w'))
  have hm : ((z, ε * s) : ℝ × ℝ) ∈ bandRect := ⟨hq.subset k hz, sign_mul_mem_Icc hε hs⟩
  have := hq.immersion k _ hm (a₁ := ((w.1 * d, ε * w.2) : ℝ × ℝ))
    (a₂ := ((w'.1 * d, ε * w'.2) : ℝ × ℝ)) (by rw [band_apply, band_apply]; exact hww)
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  exact Prod.ext (mul_right_cancel₀ hd (congrArg Prod.fst this :))
    (mul_left_cancel₀ hε0 (congrArg Prod.snd this :))

/-- Strips over two curves meet only over one point, at one level. -/
theorem sweptStrip_eq [T2Space F] (hq : IsPieceFamily q D) {Q' : Set ℝ}
    (h : RunsOnPieces q D Q γ) (h' : RunsOnPieces q D Q' γ') {v v' s s' : ℝ} (hv : v ∈ Q)
    (hv' : v' ∈ Q') (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (he : sweptStrip o q D Q γ (v, s) = sweptStrip o q D Q' γ' (v', s')) :
    (γ v).proj = (γ' v').proj ∧ (γ v = γ' v' → velOn Q γ v = velOn Q' γ' v' → s = s') := by
  obtain ⟨k, z, hz, -, ε, -, hε, hzv, -, e, -, -⟩ :=
    h.exists_hasMFDerivWithinAt (o := o) hq hv hs
  obtain ⟨l, y, hy, -, η, -, hη, hyv, -, e', -, -⟩ :=
    h'.exists_hasMFDerivWithinAt (o := o) hq hv' hs'
  rw [e, e'] at he
  obtain ⟨δ, -, hag⟩ := hq.agree k l z hz y hy _ (sign_mul_mem_Icc hε hs) _
    (sign_mul_mem_Icc hη hs') he
  have h0 := hag 0 (by norm_num)
  rw [mul_zero, hzv, hyv] at h0
  refine ⟨h0, fun hγ hV => ?_⟩
  have e2 : sweptStrip o q D Q γ (v, s) = sweptStrip o q D Q γ (v, s') := by
    rw [e, he, ← e']
    show sectionPoint o q D (γ' v') (velOn Q' γ' v') s' = sectionPoint o q D (γ v) (velOn Q γ v) s'
    rw [hγ, hV]
  obtain ⟨k, δ, hδ, σ, x, hσ, -, hch⟩ := h.exists_chart (o := o) hq hv
  obtain ⟨hxD, -, -, -, -, hsec⟩ := hch v ⟨hv, by linarith, by linarith⟩
  have e3 := (hsec s hs).symm.trans (e2.trans (hsec s' hs'))
  have := congrArg Prod.snd (hq.injOn k (⟨hq.subset k hxD, sign_mul_mem_Icc hσ hs⟩ :
    (x v, σ * s) ∈ bandRect) ⟨hq.subset k hxD, sign_mul_mem_Icc hσ hs'⟩ e3)
  rcases hσ with rfl | rfl <;> simpa using this

/-- Framed curves of a marked surface which run on pieces, whose end sections lie at one height
and meet the marked points only in the middle, and which are good there. -/
structure IsPiecesFor (B : Set F) {n m : ℕ} (q : K → ℝ × ℝ → F × ℝ) (D : K → Set ℝ)
    (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F) : Prop where
  family : IsPieceFamily q D
  loops : ∀ i, RunsOnPieces q D univ (loop i)
  arcs : ∀ j, RunsOnPieces q D (Icc 0 1) (arc j)
  boundary : ∀ k, ∀ x ∈ D k, ∀ s ∈ Icc (-1 : ℝ) 1,
    ((𝓡∂ 2).IsBoundaryPoint (q k (x, s)).1 ↔ (𝓡∂ 2).IsBoundaryPoint (q k (x, 0)).1)
  height : ∀ k, ∀ x ∈ D k, (𝓡∂ 2).IsBoundaryPoint (q k (x, 0)).1 →
    ∀ s ∈ Icc (-1 : ℝ) 1, (q k (x, s)).2 = (q k (x, 0)).2
  point : ∀ k, ∀ x ∈ D k, (𝓡∂ 2).IsBoundaryPoint (q k (x, 0)).1 →
    ∀ s ∈ Icc (-1 : ℝ) 1, (q k (x, s)).1 ∈ B → s = 0
  good : ∀ k, ∀ x ∈ D k, (𝓡∂ 2).IsBoundaryPoint (q k (x, 0)).1 →
    ∀ s ∈ Icc (-1 : ℝ) 1, (bandVel (q k) (x, s)).1 0 ≠ 0

/-- The velocity of a periodic curve has its period. -/
theorem velOn_univ_add_one (hγ : ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t) (t : ℝ) : velOn univ γ (t + 1) = velOn univ γ t := by
  have hs : ContMDiff 𝓘(ℝ) thickeningModel ∞ (fun v => (γ v).proj) :=
    (Bundle.contMDiff_proj _).comp hγ
  have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => u + 1) t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).add_const _).hasMFDerivAt
  have h := (hs.mdifferentiableAt (by simp) (x := t + 1)).hasMFDerivAt.comp t hd
  rw [show (fun v => (γ v).proj) ∘ (fun u : ℝ => u + 1) = fun v => (γ v).proj from
    funext fun u => congrArg Bundle.TotalSpace.proj (hper u)] at h
  simp only [velOn, mfderivWithin_univ]
  exact (congrArg (fun L : ℝ →L[ℝ] Vec3 => L 1) h.mfderiv).symm

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem interior_thickening_iff (p : F × ℝ) :
    thickeningModel.IsInteriorPoint p ↔ (𝓡∂ 2).IsInteriorPoint p.1 := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact not_congr TangleStack.mem_boundary_prod_real_iff

/-- **Bands from pieces.**  Curves which run on pieces are the axis of good bands of a link, made
of the allowed sections with middle point on the curves. -/
theorem exists_isGoodParam_of_pieces [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡∂ 2) F)
    {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (hT : IsMarkedCurves B loop arc) (hp : IsPiecesFor B q D loop arc) :
    ∃ (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ),
      IsGoodParam B c a ∧ IsAxis B c a loop arc ∧
      (∀ j b, (a j (endTime b, 0)).1 ∈ B) ∧
      bandSystemSet c a = {z | ∃ k, ∃ x ∈ D k,
        q k (x, 0) ∈ ((⋃ i, range fun t => (loop i t).proj) ∪
          ⋃ j, (fun t => (arc j t).proj) '' Icc 0 1) ∧ ∃ s ∈ Icc (-1 : ℝ) 1, q k (x, s) = z} := by
  have hq := hp.family
  have hI0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  set G : Fin n → ℝ × ℝ → F × ℝ := fun i => sweptStrip o q D univ (loop i) with hG
  set a : Fin m → ℝ × ℝ → F × ℝ := fun j => sweptStrip o q D (Icc 0 1) (arc j) with ha
  have hGp : ∀ i v s, G i (v + 1, s) = G i (v, s) := fun i v s => by
    show sectionPoint o q D _ _ s = sectionPoint o q D _ _ s
    rw [hT.loops.periodic i v, velOn_univ_add_one (hT.loops.smooth i) (hT.loops.periodic i) v]
  have hGi : ∀ i v, ∀ s ∈ Icc (-1 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (G i (v, s)).1 := by
    intro i v s hs
    obtain ⟨k, z, hz, -, ε, -, hε, hzv, -, e, -, -⟩ :=
      (hp.loops i).exists_hasMFDerivWithinAt (o := o) hq (mem_univ v) hs
    rw [hG]
    simp only
    rw [e, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      hp.boundary k z hz _ (sign_mul_mem_Icc hε hs), hzv,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hT.loop_interior i v
  have hloc : ∀ i v s, |s| ≤ 1 → ∃ O ∈ 𝓝 ((v, s) : ℝ × ℝ), ∃ R : ℝ × ℝ → F × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ R O ∧ ∀ p ∈ O, |p.2| ≤ 1 → G i p = R p :=
    fun i v s hs => RibbonSurgery.exists_extension_of_contMDiffOn_rect
      (u := v - 1) (v := v + 1) (((hp.loops i).contMDiffOn_sweptStrip (o := o) hq).mono
        (prod_mono_left (subset_univ _))) ⟨by linarith, by linarith⟩ (abs_le.1 hs)
      ((interior_thickening_iff _).2 (hGi i v s (abs_le.1 hs)))
  choose c hcs hcp hcG using fun i => exists_contMDiff_periodic_eqOn_strip (G i)
    (fun v s _ => hGp i v s)
    (fun v s hs => (interior_thickening_iff _).2 (hGi i v s (abs_le.1 hs))) (hloc i)
  have hcd : ∀ i, ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) p =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (G i) (univ ×ˢ Icc (-1) 1) p := fun i p hp' => by
    have hm : p ∈ univ ×ˢ Icc (-1 : ℝ) 1 := ⟨trivial, abs_le.1 hp'⟩
    rw [← mfderivWithin_eq_mfderiv ((uniqueDiffOn_strip (.inl rfl)) p hm).uniqueMDiffWithinAt
      ((hcs i).mdifferentiableAt (by simp))]
    exact mfderivWithin_congr (fun z hz => hcG i z.1 z.2 (abs_le.2 hz.2)) (hcG i p.1 p.2 hp')
  have hab : ∀ j, ∀ p ∈ bandRect,
      a j p ∈ thickeningModel.boundary (F × ℝ) ↔ p.1 = 0 ∨ p.1 = 1 := by
    rintro j ⟨v, s⟩ ⟨hv, hs⟩
    obtain ⟨k, z, hz, -, ε, -, hε, hzv, -, e, -, -⟩ :=
      (hp.arcs j).exists_hasMFDerivWithinAt (o := o) hq hv hs
    rw [TangleStack.mem_boundary_prod_real_iff, ha]
    simp only
    rw [e]
    refine (hp.boundary k z hz _ (sign_mul_mem_Icc hε hs)).trans ?_
    rw [hzv]
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hne
      push Not at hne
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 h
        (hT.arc_interior j v ⟨hv.1.lt_of_ne fun e => hne.1 e.symm, hv.2.lt_of_ne hne.2⟩)
    · rintro (h | h) <;> subst h
      exacts [hT.end_boundary j false, hT.end_boundary j true]
  have hbs : IsBandSystem thickeningModel c a := by
    refine ⟨⟨hcs, hcp, fun i v s hs => ?_, fun i j v s v' s' hs hs' he => ?_,
      fun i v s hs => ?_⟩, fun j => (hp.arcs j).contMDiffOn_sweptStrip hq, fun j p hp' =>
        (hp.arcs j).injective_mfderivWithin_sweptStrip hq hp'.1 hp'.2, ?_, hab, ?_⟩
    · rw [hcd i (v, s) hs]
      exact (hp.loops i).injective_mfderivWithin_sweptStrip hq (mem_univ v) (abs_le.1 hs)
    · rw [hcG i v s hs, hcG j v' s' hs'] at he
      obtain ⟨h0, h1⟩ := sweptStrip_eq hq (hp.loops i) (hp.loops j) (mem_univ _) (mem_univ _)
        (abs_le.1 hs) (abs_le.1 hs') he
      obtain ⟨hij, k, hk⟩ := hT.loops.injective i j v v' h0
      subst hij
      have hper : Periodic (fun t => (loop i t, velOn univ (loop i) t)) 1 := fun t => Prod.ext
        (hT.loops.periodic i t) (velOn_univ_add_one (hT.loops.smooth i) (hT.loops.periodic i) t)
      have := (hper.int_mul k) v
      rw [mul_one, ← hk] at this
      exact ⟨rfl, h1 (congrArg Prod.fst this).symm (congrArg Prod.snd this).symm, k, hk⟩
    · rw [hcG i v s hs, interior_thickening_iff]
      exact hGi i v s (abs_le.1 hs)
    · rintro j j' ⟨v, s⟩ hp1 ⟨v', s'⟩ hp2 he
      obtain ⟨h0, h1⟩ := sweptStrip_eq hq (hp.arcs j) (hp.arcs j') hp1.1 hp2.1 hp1.2 hp2.2 he
      obtain ⟨rfl, rfl⟩ := hT.injective j j' v hp1.1 v' hp2.1 h0
      exact ⟨rfl, congrArg (Prod.mk v) (h1 rfl rfl)⟩
    · rw [disjoint_left]
      rintro z ⟨i, v, s, hs, rfl⟩ hz
      obtain ⟨j, ⟨v', s'⟩, hp', he⟩ := mem_iUnion.1 hz
      rw [hcG i v s hs] at he
      exact hT.disjoint i j v v' hp'.1 (sweptStrip_eq hq (hp.loops i) (hp.arcs j) (mem_univ v)
        hp'.1 (abs_le.1 hs) hp'.2 he.symm).1
  have hend0 : ∀ j b, a j (endTime b, 0) = (arc j (endTime b)).proj := fun j b =>
    (hp.arcs j).sweptStrip_zero hq (endTime_mem b)
  have huniq : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 ∈ B → s = 0 := by
    intro j t ht s hs hB
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    obtain ⟨k, z, hz, -, ε, -, hε, hzv, -, e, -, -⟩ :=
      (hp.arcs j).exists_hasMFDerivWithinAt (o := o) hq htI hs
    rw [ha] at hB
    simp only at hB
    rw [e] at hB
    have hb : (𝓡∂ 2).IsBoundaryPoint (q k (z, 0)).1 := by
      rw [hzv]
      rcases ht with rfl | rfl
      exacts [hT.end_boundary j false, hT.end_boundary j true]
    have := hp.point k z hz hb _ (sign_mul_mem_Icc hε hs) hB
    rcases hε with rfl | rfl <;> simpa using this
  have hlev : ∀ j, ∀ p ∈ bandRect, ∀ p' ∈ bandRect, p.1 = p'.1 → p.1 = 0 ∨ p.1 = 1 →
      (a j p).2 = (a j p').2 := by
    rintro j ⟨v, s⟩ hp1 ⟨v', s'⟩ hp2 (rfl : v = v') hv
    have h0 : ∀ r ∈ Icc (-1 : ℝ) 1, (a j (v, r)).2 = (arc j v).proj.2 := by
      intro r hr
      obtain ⟨k, z, hz, -, ε, -, hε, hzv, -, e, -, -⟩ :=
        (hp.arcs j).exists_hasMFDerivWithinAt (o := o) hq hp1.1 hr
      rw [ha]
      simp only
      rw [e, hp.height k z hz ?_ _ (sign_mul_mem_Icc hε hr), hzv]
      rw [hzv]
      rcases hv with h | h <;> subst h
      exacts [hT.end_boundary j false, hT.end_boundary j true]
    exact (h0 s hp1.2).trans (h0 s' hp2.2).symm
  have hlevel : ∀ j b, endLevel B (a j) (endTime b) = 0 := by
    intro j b
    have ht : endTime b ∈ ({0, 1} : Set ℝ) := by cases b <;> simp [endTime]
    obtain ⟨h1, h2⟩ := Classical.epsilon_spec
      (p := fun s => s ∈ Icc (-1 : ℝ) 1 ∧ (a j (endTime b, s)).1 ∈ B)
      ⟨0, hI0, by rw [hend0]; exact hT.end_mem j b⟩
    exact huniq j _ ht _ h1 h2
  have hcore : ∀ j, coreLevel B (a j) = levelLine 0 0 := fun j => by
    have h0 := hlevel j false
    have h1 := hlevel j true
    simp only [endTime, cond_false, cond_true] at h0 h1
    rw [coreLevel, h0, h1]
  have hline : ∀ t, levelLine 0 0 t = 0 := fun t => by simp [levelLine]
  have hgood : ∀ j, IsGood (a j) := by
    rintro j ⟨v, s⟩ ⟨hv, hs⟩ hve
    obtain ⟨k, z, hz, d, ε, hd, hε, hzv, -, -, -, hD⟩ :=
      (hp.arcs j).exists_hasMFDerivWithinAt (o := o) hq hv hs
    have hb : (𝓡∂ 2).IsBoundaryPoint (q k (z, 0)).1 := by
      rw [hzv]
      rcases hve with h | h <;> subst h
      exacts [hT.end_boundary j false, hT.end_boundary j true]
    rw [show bandVel (a j) (v, s) = _ from hD (1, 0)]
    simpa using mul_ne_zero hd (hp.good k z hz hb _ (sign_mul_mem_Icc hε hs))
  have hfr : ∀ {Q : Set ℝ} {γ : ℝ → FramedPoint F}, RunsOnPieces q D Q γ → ∀ v ∈ Q,
      LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (sweptStrip o q D Q γ)
        (Q ×ˢ Icc (-1) 1) (v, 0) (1, 0) : Vec3),
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (sweptStrip o q D Q γ)
        (Q ×ˢ Icc (-1) 1) (v, 0) (0, 1) : Vec3), (γ v).vector] := by
    intro Q γ h v hv
    obtain ⟨k, z, hz, d, ε, hd, hε, hzv, -, -, -, hD⟩ :=
      h.exists_hasMFDerivWithinAt (o := o) hq hv hI0
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have h3 := (h.transversal k z hz v hv hzv).units_smul ![Units.mk0 d hd, Units.mk0 ε hε0, 1]
    have e1 : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (sweptStrip o q D Q γ)
        (Q ×ˢ Icc (-1) 1) (v, 0) (1, 0) : Vec3) = d • bandVel (q k) (z, 0) := by
      refine (hD (1, 0)).trans ?_
      simp
      rfl
    have e2 : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (sweptStrip o q D Q γ)
        (Q ×ˢ Icc (-1) 1) (v, 0) (0, 1) : Vec3) = ε • bandAcross (q k) (z, 0) := by
      refine (hD (0, 1)).trans ?_
      simp
      rfl
    have e : (![Units.mk0 d hd, Units.mk0 ε hε0, 1] •
        ![bandVel (q k) (z, 0), bandAcross (q k) (z, 0), (γ v).vector]) =
        ![d • bandVel (q k) (z, 0), ε • bandAcross (q k) (z, 0), (γ v).vector] := by
      funext i
      fin_cases i <;> simp [Units.smul_def]
    rw [e] at h3
    rw [e1, e2]
    exact h3
  have hnormal : ∀ j, IsNormal (a j) (levelLine 0 0) fun t => (arc j t).vector := fun j =>
    ⟨(hT.smooth j).congr fun t ht => framedPoint_ext
      (by rw [hline]; exact (hp.arcs j).sweptStrip_zero hq ht) rfl,
      fun t ht => by rw [hline]; exact hfr (hp.arcs j) t ht, hT.vertical j⟩
  refine ⟨c, a, ⟨⟨hbs, hlev, fun j t ht => ?_, fun j => isUntwistedBand_of_isNormal o
    (isBandSystem_single_iff.2
      ⟨hbs.2.1 j, hbs.2.2.1 j, fun p hp1 p' hp2 e => (hbs.2.2.2.1 j j p hp1 p' hp2 e).2, hab j⟩)
    (hlev j) (hgood j) hI0 hI0 (hnormal j)⟩, hgood⟩,
    ⟨hT, fun i t => ?_, fun i t => ?_, fun j t ht => ?_, fun j => ?_⟩, fun j b => ?_, ?_⟩
  · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨(t, 0), ⟨⟨htI, hI0⟩, rfl, ?_⟩, ?_⟩
    · rcases ht with rfl | rfl
      · exact by rw [show (a j (0, 0)).1 = _ from congrArg Prod.fst (hend0 j false)]; exact
          hT.end_mem j false
      · exact by rw [show (a j (1, 0)).1 = _ from congrArg Prod.fst (hend0 j true)]; exact
          hT.end_mem j true
    · rintro ⟨t', s⟩ ⟨hp', (rfl : t' = t), hB⟩
      rw [huniq j t' ht s hp'.2 hB]
  · rw [hcG i t 0 (by norm_num)]
    exact ((hp.loops i).sweptStrip_zero hq (mem_univ t)).symm
  · show LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) (1, 0) : Vec3),
      (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) (0, 1) : Vec3), _]
    rw [hcd i (t, 0) (by norm_num)]
    exact hfr (hp.loops i) t (mem_univ t)
  · rw [hcore, hline]
    exact ((hp.arcs j).sweptStrip_zero hq ht).symm
  · rw [hcore]
    exact hnormal j
  · rw [hend0]
    exact hT.end_mem j b
  · have hmem : ∀ {Q : Set ℝ} {γ : ℝ → FramedPoint F}, RunsOnPieces q D Q γ → ∀ v ∈ Q,
        ∀ s ∈ Icc (-1 : ℝ) 1, ∃ k, ∃ x ∈ D k, q k (x, 0) = (γ v).proj ∧
          ∃ r ∈ Icc (-1 : ℝ) 1, q k (x, r) = sweptStrip o q D Q γ (v, s) := by
      intro Q γ h v hv s hs
      obtain ⟨k, z, hz, -, ε, -, hε, hzv, -, e, -, -⟩ :=
        h.exists_hasMFDerivWithinAt (o := o) hq hv hs
      exact ⟨k, z, hz, hzv, _, sign_mul_mem_Icc hε hs, e.symm⟩
    have hfill : ∀ {Q : Set ℝ} {γ : ℝ → FramedPoint F}, RunsOnPieces q D Q γ → ∀ v ∈ Q,
        ∀ k, ∀ x ∈ D k, q k (x, 0) = (γ v).proj → ∀ s ∈ Icc (-1 : ℝ) 1,
          ∃ r ∈ Icc (-1 : ℝ) 1, sweptStrip o q D Q γ (v, r) = q k (x, s) := by
      intro Q γ h v hv k x hx hxv s hs
      obtain ⟨l, z, hz, -, ε, -, hε, hzv, -, -, -, -⟩ :=
        h.exists_hasMFDerivWithinAt (o := o) hq hv hI0
      obtain ⟨k', δ', hδ', σ, y, hσ, -, hch⟩ := h.exists_chart (o := o) hq hv
      obtain ⟨hyD, hyv, -, -, -, hsec⟩ := hch v ⟨hv, by linarith, by linarith⟩
      obtain ⟨δ, hδ, hag⟩ := hq.agree k k' x hx (y v) hyD 0 hI0 0 hI0 (hxv.trans hyv.symm)
      refine ⟨σ * (δ * s), sign_mul_mem_Icc hσ (sign_mul_mem_Icc hδ hs), ?_⟩
      rw [show sweptStrip o q D Q γ (v, σ * (δ * s)) = _ from
        hsec _ (sign_mul_mem_Icc hσ (sign_mul_mem_Icc hδ hs)), hag s hs, ← mul_assoc σ,
        show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
    ext z
    constructor
    · rintro (⟨i, v, s, hs, rfl⟩ | hz)
      · rw [hcG i v s hs]
        obtain ⟨k, x, hx, hxv, r⟩ := hmem (hp.loops i) v (mem_univ v) s (abs_le.1 hs)
        exact ⟨k, x, hx, .inl (mem_iUnion.2 ⟨i, v, hxv.symm⟩), r⟩
      · obtain ⟨j, ⟨v, s⟩, hp', rfl⟩ := mem_iUnion.1 hz
        obtain ⟨k, x, hx, hxv, r⟩ := hmem (hp.arcs j) v hp'.1 s hp'.2
        exact ⟨k, x, hx, .inr (mem_iUnion.2 ⟨j, v, hp'.1, hxv.symm⟩), r⟩
    · rintro ⟨k, x, hx, hT', s, hs, rfl⟩
      rcases hT' with h | h
      · obtain ⟨i, v, hv⟩ := mem_iUnion.1 h
        obtain ⟨r, hr, e⟩ := hfill (hp.loops i) v (mem_univ v) k x hx hv.symm s hs
        exact .inl ⟨i, v, r, abs_le.2 hr, (hcG i v r (abs_le.2 hr)).trans e⟩
      · obtain ⟨j, v, hv, hv'⟩ := mem_iUnion.1 h
        obtain ⟨r, hr, e⟩ := hfill (hp.arcs j) v hv k x hx hv'.symm s hs
        exact .inr (mem_iUnion.2 ⟨j, (v, r), ⟨hv, hr⟩, e⟩)

end Skein.MarkedBridge
