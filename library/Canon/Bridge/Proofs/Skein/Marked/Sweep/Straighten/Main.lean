/-
A tangle with a null square is straightened in a thin collar.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Straighten.CollarShift
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Straighten.EndCoords
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Straighten.EndParameter
import Canon.Bridge.Proofs.Skein.Marked.Sweep.Straighten.Shift
import Canon.Bridge.Proofs.Skein.Marked.Sweep.StripExists
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.LinkSpan

/-!
# Straightening in a thin collar

The wall is shifted, depth by depth, so that the arcs run radially near their ends over a boundary
circle; then the collar is made so thin that it meets the tangle only there, and the parameters of
the arcs are changed so that they pass through it at constant speed.  The square is carried along.

## Main results

* `Skein.MarkedBridge.exists_straightened`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier}

/-- A shift keeps the depths: it brings to given depths only points over those depths. -/
theorem IsShift.exists_depth_of_collarShift_mem {V : (ℝ × ℝ) × ℝ → ℝ × ℝ} (hV : IsShift V)
    (h : IsCollarStrip S π) (s : ℝ) {y : S.carrier × ℝ} {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 2) {θ : ℝ}
    (hy : (collarShift π V s y).1 = π (θ, r)) : ∃ z : ℝ × ℝ, y = wallMap π r z := by
  by_cases hex : ∃ q ∈ collarDomain, collarMap π q = y
  · obtain ⟨q, hq, rfl⟩ := hex
    rw [hV.collarShift_collarMap h s hq] at hy
    obtain ⟨e, -⟩ := (h.strip.eq_iff _ (IsShift.shiftCoord_mem s hq).1 (θ, r) ⟨trivial, hr⟩).1 hy
    have e' : q.1.2 = r := e
    exact ⟨(q.1.1, q.2), by rw [← e']; rfl⟩
  · rw [collarShift, dif_neg hex] at hy
    exact absurd ⟨((θ, r), y.2), ⟨⟨trivial, hr⟩, trivial⟩, Prod.ext hy.symm rfl⟩ hex

/-- An increasing change of the parameters of the arcs and a move which fixes the wall carry a null
square along. -/
theorem IsNullSquare.move {α β : Canon.Skein.StatedTangle S.punctured} {π₁ : ℝ × ℝ → S.carrier}
    {x : α.End → ℝ × ℝ} {i : Fin α.numArcs} {w : ℝ → ℝ × ℝ} {Q : ℝ × ℝ → S.carrier × ℝ}
    (hQ : IsNullSquare π α i x w Q) (hπ : IsBoundaryStrip S π) {M : S.carrier × ℝ → S.carrier × ℝ}
    (hM : IsWallMove M) {θ : Fin α.numArcs → ℝ → ℝ} (hθ : ∀ j, IsArcParameter (θ j))
    (hn : β.numArcs = α.numArcs) {i' : Fin β.numArcs} (hii : Fin.cast hn i' = i)
    {x' : β.End → ℝ × ℝ} (hxx : ∀ p : β.End, x' p = x (Fin.cast hn p.1, p.2))
    (harc : ∀ j t, arcCurve β j t = M (arcCurve α (Fin.cast hn j) (θ (Fin.cast hn j) t)))
    (hloop : ∀ j t, ∃ j' t', inclMap S.punctured (β.loop j t).proj =
      M (inclMap S.punctured (α.loop j' t').proj))
    (hends : ∀ p : β.End, p ∈ collarEnds π₁ β ↔ (Fin.cast hn p.1, p.2) ∈ collarEnds π α)
    (hwall : ∀ y : ℝ × ℝ, wallMap π₁ 0 y = wallMap π 0 y) :
    IsNullSquare π₁ β i' x' w
      fun p => M (Q ((1 - (1 - p.2)) * p.1 + (1 - p.2) * θ i p.1, p.2)) := by
  let φ : ℝ × ℝ → ℝ := fun p => (1 - (1 - p.2)) * p.1 + (1 - p.2) * θ i p.1
  have hφm : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → φ p ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ((hθ i).mix ⟨sub_nonneg.2 hp.2.2, sub_le_self 1 hp.2.1⟩).mapsTo hp.1
  have hfix : ∀ y : ℝ × ℝ, M (wallMap π 0 y) = wallMap π 0 y := fun y =>
    hM.fix _ ((hπ.mem_boundary_iff (y.1, 0) ⟨trivial, le_rfl, two_pos⟩).2 rfl)
  refine ⟨fun b => (hends _).2 (hii ▸ hQ.mem_collarEnds b), hQ.continuousOn_side,
    hQ.side_injective, ?_, ?_, hQ.horizontal_first, hQ.horizontal_last, hQ.side_height,
    fun s hs p hp hpi => ?_, ?_, fun t ht => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun p hp hp2 => ?_, fun p hp => ?_⟩
  · rw [hxx, hii]; exact hQ.side_first
  · rw [hxx, hii]; exact hQ.side_last
  · intro k
    rw [hxx]
    exact hQ.side_avoid s hs (Fin.cast hn p.1, p.2) ((hends p).1 hp)
      (fun e => hpi (Fin.cast_injective hn (e.trans hii.symm))) k
  · exact hM.smooth.continuous.comp_continuousOn (hQ.continuousOn.comp
      (Continuous.continuousOn (by have := (hθ i).contDiff.continuous; fun_prop))
        fun p hp => ⟨hφm p hp, hp.2⟩)
  · show M (Q (φ (t, 0), 0)) = _
    simp only [φ, sub_zero, sub_self, zero_mul, zero_add, one_mul]
    rw [hQ.bottom _ ((hθ i).mapsTo ht), harc, hii]
  · show M (Q (φ (1, s), s)) = _
    simp only [φ, (hθ i).map_one]
    rw [show (1 - (1 - s)) * 1 + (1 - s) * 1 = 1 by ring, hQ.right s hs, hfix, hwall]
  · show M (Q (φ (1 - s, 1), 1)) = _
    simp only [φ, sub_self, sub_zero, one_mul, zero_mul, add_zero]
    rw [hQ.top s hs, hfix, hwall]
  · show M (Q (φ (0, 1 - s), 1 - s)) = _
    simp only [φ, (hθ i).map_zero, mul_zero, add_zero]
    rw [hQ.left s hs, hfix, hwall]
  · rintro ⟨t, ht, e⟩
    rw [harc, hii] at e
    exact hQ.off_arc (φ p, p.2) ⟨hφm p hp, hp.2⟩ hp2
      ⟨θ i t, (hθ i).mapsTo ht, hM.injective e⟩
  · intro hmem
    refine hQ.off (φ p, p.2) ⟨hφm p hp, hp.2⟩ ?_
    rcases hmem with (h | h) | h
    · obtain ⟨j, t, e⟩ := mem_iUnion.1 h
      obtain ⟨j', t', e'⟩ := hloop j t
      exact .inl (.inl (mem_iUnion.2 ⟨j', t', hM.injective (e'.symm.trans e)⟩))
    · obtain ⟨j, hj, t, ht, e⟩ := mem_iUnion₂.1 h
      rw [harc] at e
      exact .inl (.inr (mem_iUnion₂.2 ⟨Fin.cast hn j, fun hc => hj (Fin.cast_injective hn
        (hc.trans hii.symm)), θ _ t, (hθ _).mapsTo ht, hM.injective e⟩))
    · exact .inr ⟨trivial, fun hin => h.2 (hM.height _ hin)⟩

/-- The ends over the circle read by depth, with a shift which straightens them. -/
theorem exists_straightening_shift (hC : IsCollarStrip S π)
    {α : Canon.Skein.StatedTangle S.punctured} {x : α.End → ℝ × ℝ}
    (hx : ∀ p ∈ collarEnds π α, arcCurve α p.1 (endTime p.2) = wallMap π 0 (x p)) :
    ∃ (L : α.End → ℝ → ℝ) (η : α.End → ℝ) (r₀ : ℝ) (V : (ℝ × ℝ) × ℝ → ℝ × ℝ),
      (∀ p, ContDiff ℝ ∞ (L p) ∧ L p 0 = 0 ∧ 0 < deriv (L p) 0) ∧ (∀ p, 0 < η p) ∧
      0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ IsShift V ∧
      (∀ p ∈ collarEnds π α, ∀ r ∈ Icc 0 r₀, collarShift π V 1
        (arcCurve α p.1 (cond p.2 (1 - L p r) (L p r))) = wallMap π r (x p)) ∧
      ∀ p ∈ collarEnds π α, ∀ τ ∈ Icc 0 (η p), ∀ r z, r ∈ Icc 0 r₀ →
        arcCurve α p.1 (cond p.2 (1 - τ) τ) = wallMap π r z → τ = L p r := by
  classical
  choose lam X η ε₁ hη hη4 hε₁ hlam hlam0 hlamd hX hX0 hlamr huniq using
    fun p : collarEnds π α => hC.exists_depthCoords (p := p.1) (hx p.1 p.2)
  obtain ⟨R, hR, hR2, hRε⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ ∀ p, R ≤ ε₁ p := by
    obtain ⟨R, ⟨h1, h2⟩, h3⟩ := (((eventually_all.2 fun p => nhdsWithin_le_nhds
      (eventually_le_nhds (hε₁ p))).and (nhdsWithin_le_nhds (eventually_le_nhds
        (by norm_num : (0 : ℝ) < 1 / 2)))).and
          (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)).exists
    exact ⟨R, h3, h2, h1⟩
  have hdist : ∀ (p q : collarEnds π α) (k : ℤ), x q = x p + ((k : ℝ), 0) → p = q := by
    intro p q k hk
    have e : wallMap π 0 (x q) = wallMap π 0 (x p) := by
      rw [hk]
      refine Prod.ext ?_ (by simp [wallMap])
      simpa [wallMap] using hC.strip.apply_add_int (p := ((x p).1, 0))
        ⟨trivial, le_rfl, two_pos⟩ k
    rw [← hx _ p.2, ← hx _ q.2] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain ⟨h1, h2⟩ := α.isTangleBand.injective _ _ _ (endTime_mem_Icc _) _ (endTime_mem_Icc _)
      (Prod.ext (Subtype.ext e1) e2)
    have hinj : Injective endTime := fun a b => by cases a <;> cases b <;> simp [endTime]
    exact (Subtype.ext (Prod.ext h1 (hinj h2))).symm
  have hx01 : ∀ p : collarEnds π α, (x p).2 ∈ Ioo (0 : ℝ) 1 := fun p => by
    have := α.isTangleBand.arc_height p.1.1 _ (endTime_mem_Icc p.1.2)
    have e : (arcCurve α p.1.1 (endTime p.1.2)).2 = (x p).2 := congrArg Prod.snd (hx _ p.2)
    exact e ▸ this
  obtain ⟨r₀, V, hr₀, hr₀R, hV, hVp, hV0, hVd, hVh, hVs, hVX⟩ :=
    exists_radialShift hdist hx01 hX (fun p => hX0 p) hR
  have hShift : IsShift V :=
    ⟨hV, hVp, hV0, fun y r hr => hVd y r (by linarith), hVh, hVs⟩
  refine ⟨fun p => if hp : p ∈ collarEnds π α then lam ⟨p, hp⟩ else id,
    fun p => if hp : p ∈ collarEnds π α then η ⟨p, hp⟩ else 1, r₀, V, fun p => ?_, fun p => ?_,
    hr₀, hr₀R.trans hR2, hShift, fun p hp r hr => ?_, fun p hp τ hτ r z hr e => ?_⟩
  · by_cases hp : p ∈ collarEnds π α
    · simp only [dif_pos hp]
      exact ⟨hlam _, hlam0 _, hlamd _⟩
    · simp only [dif_neg hp]
      exact ⟨contDiff_id, rfl, by simp⟩
  · by_cases hp : p ∈ collarEnds π α
    · simp only [dif_pos hp]
      exact hη _
    · simp only [dif_neg hp]
      exact one_pos
  · simp only [dif_pos hp]
    rw [(hlamr ⟨p, hp⟩ r ⟨hr.1, hr.2.trans (hr₀R.trans (hRε _))⟩).2]
    show collarShift π V 1 (collarMap π (collarPoint r (X ⟨p, hp⟩ r))) = _
    rw [hShift.collarShift_collarMap hC 1 (collarPoint_mem ⟨hr.1, by linarith [hr.2]⟩ _)]
    simp only [shiftCoord, collarPoint, Prod.mk.eta, one_smul, hVX ⟨p, hp⟩ _ hr, add_sub_cancel]
    rfl
  · simp only [dif_pos hp] at hτ ⊢
    exact huniq ⟨p, hp⟩ τ hτ r z ⟨hr.1, hr.2.trans (hr₀R.trans (hRε _))⟩ e

/-- Small depths over the circle are met only near the ends of the tangle there. -/
theorem exists_pos_forall_near_end (hπ : IsBoundaryStrip S π)
    (α : Canon.Skein.StatedTangle S.punctured) {η : α.End → ℝ} (hη : ∀ p, 0 < η p) :
    ∃ e > 0, ∀ q ∈ stripDomain, q.2 < e →
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arcCurve α j t).1 = π q →
        ∃ b, (j, b) ∈ collarEnds π α ∧ cond b (1 - t) t < η (j, b)) ∧
      ∀ j t, ((α.loop j t).proj.1 : S.carrier) ≠ π q := by
  classical
  let far : Set (S.carrier) :=
    (⋃ j, (fun t => (arcCurve α j t).1) ''
      (Icc (0 : ℝ) 1 ∩ ⋂ (b) (_ : (j, b) ∈ collarEnds π α),
        {t | η (j, b) ≤ cond b (1 - t) t})) ∪
    ⋃ j, range fun t => ((α.loop j t).proj.1 : S.carrier)
  have hfar : IsClosed far := by
    have hproj : Continuous fun q : FramedPoint S.punctured => ((q.proj.1 : S.carrier)) :=
      continuous_subtype_val.comp (continuous_fst.comp (FiberBundle.continuous_proj _ _))
    refine (isClosed_iUnion_of_finite fun j => ?_).union (isClosed_iUnion_of_finite fun j => ?_)
    · refine (IsCompact.image_of_continuousOn ?_ ((hproj.comp_continuousOn
        (α.isTangleBand.smooth j).continuousOn).mono inter_subset_left)).isClosed
      refine isCompact_Icc.inter_right (isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le continuous_const ?_)
      cases b <;> simp only [cond_false, cond_true] <;> fun_prop
    · exact (Function.Periodic.compact_of_continuous
        (f := fun t => ((α.loop j t).proj.1 : S.carrier))
        (fun t => congrArg (fun q : FramedPoint S.punctured => (q.proj.1 : S.carrier))
          (α.isTangleBand.loops.periodic j t)) one_ne_zero
        (hproj.comp (α.isTangleBand.loops.smooth j).continuous)).isClosed
  have hfarC : outerCircle π ⊆ farᶜ := by
    intro y hy hyf
    have hbd := hπ.outerCircle_subset_boundary hy
    rcases hyf with hyf | hyf
    · obtain ⟨j, t, ⟨ht, htη⟩, rfl⟩ := mem_iUnion.1 hyf
      simp only [mem_iInter] at htη
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0
        have h1 : η (j, false) ≤ 0 := by simpa using htη false hy
        exact absurd h1 (hη _).not_ge
      rcases ht.2.eq_or_lt with h1 | h1
      · subst h1
        have h2 : η (j, true) ≤ 0 := by simpa using htη true hy
        exact absurd h2 (hη _).not_ge
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hbd
        ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1
          (α.isTangleBand.arc_interior j t ⟨h0, h1⟩))
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hyf
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hbd
        ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (α.isTangleBand.loop_interior j t))
  obtain ⟨e, he, hthin⟩ := hπ.exists_pos_image_subset hfar.isOpen_compl hfarC
  refine ⟨e, he, fun q hq hqe => ⟨fun j t ht e' => ?_, fun j t e' =>
    hthin q hq hqe (.inr (mem_iUnion.2 ⟨j, t, e'⟩))⟩⟩
  by_contra hne
  push Not at hne
  exact hthin q hq hqe (.inl (mem_iUnion.2
    ⟨j, t, ⟨ht, mem_iInter₂.2 fun b hb => hne b hb⟩, e'⟩))

/-- **Straightening.**  A tangle with a null square over a boundary circle is isotopic to a tangle
which is straightened in a thin collar of the circle, with a null square. -/
theorem exists_straightened (hb : S.BoundaryMarked) (hπ : IsBoundaryStrip S π)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π stripDomain)
    (hd : ∀ θ, depthVelocity π θ 0 ≠ 0)
    (hi : ∀ θ : ℝ, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) π stripDomain (θ, 0)))
    {α : Canon.Skein.StatedTangle S.punctured} (hα : S.IsLink α) {x : α.End → ℝ × ℝ}
    (hx : ∀ p ∈ collarEnds π α, arcCurve α p.1 (endTime p.2) = wallMap π 0 (x p))
    {i : Fin α.numArcs} {w : ℝ → ℝ × ℝ} {Q : ℝ × ℝ → S.carrier × ℝ}
    (hQ : IsNullSquare π α i x w Q) :
    ∃ (π' : ℝ × ℝ → S.carrier) (β : Canon.Skein.StatedTangle S.punctured) (i' : Fin β.numArcs)
      (δ : ℝ) (x' : β.End → ℝ × ℝ) (Q' : ℝ × ℝ → S.carrier × ℝ),
      α.IsIsotopic β ∧ S.IsLink β ∧ IsStraightened π' β δ x' ∧
        IsNullSquare π' β i' x' w Q' := by
  classical
  have hC : IsCollarStrip S π := ⟨hπ, hs, hd, hi⟩
  obtain ⟨L, η, r₀, V, hL, hη, hr₀, hr₀2, hShift, hLr, huniq⟩ := exists_straightening_shift hC hx
  obtain ⟨e₀, he₀, hthin⟩ := exists_pos_forall_near_end hπ α hη
  -- the move
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  have hm : ∀ s, IsWallMove (collarShift π V (σ s)) := fun s =>
    hShift.isWallMove_collarShift hC (hσ s)
  set M := collarShift π V 1
  have hM : IsWallMove M := by have := hm 1; rwa [hσ1] at this
  let G : ℝ → S.punctured × ℝ → S.punctured × ℝ := fun s => restrictMove (collarShift π V (σ s))
  have hGe : ∀ s y, inclMap S.punctured (G s y) = collarShift π V (σ s) (inclMap S.punctured y) :=
    fun s y => (hm s).inclMap_restrictMove hb y
  have hGsm : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun p : ℝ × (S.punctured × ℝ) => G p.1 p.2 := by
    have hsig : ContMDiff (𝓘(ℝ).prod thickeningModel) 𝓘(ℝ) ∞
        fun p : ℝ × (S.punctured × ℝ) => σ p.1 :=
      (Real.smoothTransition.contDiff.contMDiff).comp contMDiff_fst
    have hin : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
        fun p : ℝ × (S.punctured × ℝ) => inclMap S.punctured p.2 :=
      (contMDiff_inclMap (U := S.punctured)).comp contMDiff_snd
    have h1 := (hShift.contMDiff_collarShift hC).comp (hsig.prodMk hin)
    refine ContMDiff.prodMk (f := fun p : ℝ × (S.punctured × ℝ) => (G p.1 p.2).1) ?_ ?_
    · refine (ContMDiff.subtypeVal_comp_iff (U := S.punctured) _).1 ?_
      exact (contMDiff_fst.comp h1).congr fun p => congrArg Prod.fst (hGe p.1 p.2)
    · exact (contMDiff_snd.comp h1).congr fun p => congrArg Prod.snd (hGe p.1 p.2)
  have hG0 : ∀ z, G 0 z = z := fun z => by
    have e := hGe 0 z
    rw [show σ 0 = 0 from Real.smoothTransition.zero, hShift.collarShift_zero hC] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Prod.ext (Subtype.ext e1) e2
  choose K hK hθex using fun j => exists_endParameter (hL (j, false)).1 (hL (j, true)).1
    (hL (j, false)).2.1 (hL (j, true)).2.1 (hL (j, false)).2.2 (hL (j, true)).2.2
  obtain ⟨ε, hε, hεr, hεe, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ r₀ ∧ ε < e₀ ∧ ∀ j, 8 * ε < K j := by
    have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ j, 8 * e < K j := eventually_all.2 fun j => by
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (by linarith [hK j] :
        (0 : ℝ) < K j / 8))] with e he
      linarith
    obtain ⟨e, ⟨⟨h1, h2⟩, h3⟩, h5⟩ := (((h1.and (nhdsWithin_le_nhds
      (eventually_le_nhds (half_pos hr₀)))).and (nhdsWithin_le_nhds
        (eventually_lt_nhds he₀))).and
          (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)).exists
    exact ⟨e, h5, by linarith, h3, h1⟩
  choose θ hθ hθend using fun j => hθex j (8 * ε) ⟨by positivity, hεK j⟩
  obtain ⟨hband, hiso⟩ := isIsotopic_of_wallMove α hGsm hG0 (fun s => (hm s).restrict hb) hθ
  set β : Canon.Skein.StatedTangle S.punctured := ⟨⟨α.numLoops, α.numArcs, _, _, hband⟩, α.state⟩
  have hβarc : ∀ (j : Fin α.numArcs) (t : ℝ), arcCurve β j t = M (arcCurve α j (θ j t)) :=
    fun j t => by
      show inclMap S.punctured (G 1 _) = _
      rw [hGe, hσ1]
      rfl
  have hβloop : ∀ (j : Fin α.numLoops) t, inclMap S.punctured (β.loop j t).proj =
      M (inclMap S.punctured (α.loop j t).proj) := fun j t => by
    show inclMap S.punctured (G 1 _) = _
    rw [hGe, hσ1]
  obtain ⟨hπ₁, hs₁, hd₁, hi₁, hcircle⟩ := hπ.scale hs hε (by linarith)
  set π₁ : ℝ × ℝ → S.carrier := fun p => π (p.1, ε * p.2)
  have hends : ∀ p : β.End, p ∈ collarEnds π₁ β ↔ p ∈ collarEnds π α := fun p => by
    have hbd : (𝓡∂ 2).IsBoundaryPoint (arcCurve α p.1 (endTime p.2)).1 :=
      (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary p.1 p.2)
    have e : arcCurve β p.1 (endTime p.2) = arcCurve α p.1 (endTime p.2) :=
      (hβarc p.1 (endTime p.2)).trans
        ((congrArg (fun t => M (arcCurve α p.1 t)) ((hθ p.1).map_endTime p.2)).trans
          (hM.fix _ hbd))
    have e' : ((β.endPoint p).proj.1 : S.carrier) = ((α.endPoint p).proj.1 : S.carrier) :=
      congrArg Prod.fst e
    show ((β.endPoint p).proj.1 : S.carrier) ∈ outerCircle π₁ ↔
      ((α.endPoint p).proj.1 : S.carrier) ∈ outerCircle π
    rw [hcircle, e']
  -- the change of parameter near an end over the circle
  have hθrev : ∀ j b, ∀ τ ∈ Icc (0 : ℝ) (1 / 4), θ j (cond b (1 - τ) τ) =
      cond b (1 - L (j, b) (8 * ε * τ)) (L (j, b) (8 * ε * τ)) := by
    intro j b τ hτ
    cases b
    · exact (hθend j τ hτ).1
    · show θ j (1 - τ) = 1 - L (j, true) (8 * ε * τ)
      linarith [(hθend j τ hτ).2]
  have hlen : ∀ τ ∈ Icc (0 : ℝ) (1 / 4), 8 * ε * τ ∈ Icc 0 r₀ := fun τ hτ =>
    ⟨by have := hτ.1; positivity, by nlinarith [hτ.2]⟩
  have hstr : ∀ p ∈ collarEnds π₁ β, ∀ τ ∈ Ico (0 : ℝ) (2 * (1 / 8)),
      arcCurve β p.1 (cond p.2 (1 - τ) τ) = wallMap π₁ (τ / (1 / 8)) (x p) := by
    intro p hp τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) (1 / 4) := ⟨hτ.1, by linarith [hτ.2]⟩
    rw [hβarc, hθrev p.1 p.2 τ hτ', hLr p ((hends p).1 hp) _ (hlen τ hτ')]
    simp only [wallMap, π₁]
    rw [show ε * (τ / (1 / 8)) = 8 * ε * τ by ring]
  -- the points over the thin collar
  have hnear : ∀ y : S.carrier × ℝ, (M y).1 ∈ closedCollar π₁ →
      ∃ r ∈ Icc 0 ε, ∃ z, y = wallMap π r z := by
    rintro y ⟨q, hq, hqy⟩
    have hr : ε * q.2 ∈ Icc 0 ε :=
      ⟨mul_nonneg hε.le hq.2.1, mul_le_of_le_one_right hε.le hq.2.2⟩
    exact ⟨_, hr, hShift.exists_depth_of_collarShift_mem hC 1 ⟨hr.1, by linarith [hr.2]⟩ hqy.symm⟩
  have hst : IsStraightened π₁ β (1 / 8) x := by
    refine ⟨hπ₁, hs₁, fun t => ?_, hi₁ hi, by norm_num, by norm_num, hstr, fun j t ht hmem => ?_,
      fun j t hmem => ?_⟩
    · rw [hd₁, PiLp.smul_apply, smul_eq_mul]
      exact mul_ne_zero hε.ne' (hd t)
    · rw [hβarc] at hmem
      obtain ⟨r, hr, z, hz⟩ := hnear _ hmem
      have ht' := (hθ j).mapsTo ht
      obtain ⟨b, hp, hτ⟩ := (hthin (z.1, r) ⟨trivial, hr.1, by linarith [hr.2]⟩
        (hr.2.trans_lt hεe)).1 j _ ht' (congrArg Prod.fst hz)
      set τ : ℝ := cond b (1 - θ j t) (θ j t)
      have hback : cond b (1 - τ) τ = θ j t := by cases b <;> simp [τ]
      have hτr : τ = L (j, b) r := huniq (j, b) hp τ ⟨(endDist_mem b ht').1, hτ.le⟩ r z
        ⟨hr.1, by linarith [hr.2]⟩ (by rw [hback]; exact hz)
      set τ' : ℝ := r / (8 * ε) with hτdef
      have hτ' : τ' ≤ 1 / 8 := by rw [hτdef, div_le_iff₀ (by positivity)]; linarith [hr.2]
      have hτ'0 : 0 ≤ τ' := div_nonneg hr.1 (by positivity)
      have e := hθrev j b τ' ⟨hτ'0, by linarith⟩
      rw [show 8 * ε * τ' = r by rw [hτdef]; field_simp, ← hτr, hback] at e
      have ht2 : t = cond b (1 - τ') τ' := ((hθ j).strictMono.injective e).symm
      refine ⟨b, (hends _).2 hp, ?_⟩
      rw [ht2]
      cases b <;> simpa using hτ'
    · rw [show ((β.loop j t).proj.1 : S.carrier) = (M (inclMap S.punctured (α.loop j t).proj)).1
        from congrArg Prod.fst (hβloop j t)] at hmem
      obtain ⟨r, hr, z, hz⟩ := hnear _ hmem
      exact (hthin (z.1, r) ⟨trivial, hr.1, by linarith [hr.2]⟩ (hr.2.trans_lt hεe)).2 j t
        (congrArg Prod.fst hz)
  exact ⟨π₁, β, i, 1 / 8, x, _, hiso, hα.of_isIsotopic hiso, hst,
    hQ.move hπ hM hθ (β := β) rfl rfl (fun _ => rfl) hβarc (fun j t => ⟨j, t, hβloop j t⟩) hends
      fun y => by simp [wallMap, π₁]⟩

end Skein.MarkedBridge
