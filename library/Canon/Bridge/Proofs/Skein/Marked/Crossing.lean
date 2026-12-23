/-
Strips along families of framed curves from coefficients crossing them.
-/
import Canon.Bridge.Proofs.Skein.Marked.Moved
import Canon.Bridge.Proofs.Skein.Marked.LoopReparam

/-!
# Coefficients which cross framed curves

Coefficients of a motion of the surface and a change of height cross a system of framed curves
when they are periodic along the loops, horizontal at the ends of the arcs and make positive
frames with the velocities and the framings.  Strips with such coefficients are families of germs
of bands, and coefficients which cross one member of a family of systems cross the nearby ones.

## Main definitions and results

* `Skein.MarkedBridge.IsCrossing`, `Skein.MarkedBridge.exists_isCrossing`.
* `Skein.MarkedBridge.isGermFamily_strips`: strips along families.
* `Skein.MarkedBridge.eventually_isCrossing`: crossing is open in a family.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m : ℕ} (o : ManifoldOrientation (𝓡∂ 2) F)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V × F → F}

/-- Coefficients crossing framed curves positively. -/
structure IsCrossing (P : V × F → F) (loop : Fin n → ℝ → FramedPoint F)
    (arc : Fin m → ℝ → FramedPoint F) (fl : Fin n → ℝ → V × ℝ) (f : Fin m → ℝ → V × ℝ) : Prop where
  loop_smooth : ∀ i, ContDiff ℝ ∞ (fl i)
  periodic : ∀ i, Periodic (fl i) 1
  arc_smooth : ∀ j, ContDiff ℝ ∞ (f j)
  end_zero : ∀ j b, (f j (endTime b)).2 = 0
  loop_pos : ∀ i t, 0 < vol o (loop i t).proj.1
    (curveVelocity thickeningModel (fun x => (loop i x).proj) t)
    (pushVec P (loop i t).proj.1 (fl i t).1, (fl i t).2) (loop i t).vector
  arc_pos : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < vol o (arc j t).proj.1
    (arcVelocity (fun x => (arc j x).proj) t)
    (pushVec P (arc j t).proj.1 (f j t).1, (f j t).2) (arc j t).vector

/-- The strips across loops with the coefficients `fl`. -/
def stripLoops (P : V × F → F) (fl : Fin n → ℝ → V × ℝ) (loop : Fin n → ℝ → FramedPoint F)
    (i : Fin n) : ℝ × ℝ → F × ℝ :=
  moved P (fl i) (fun _ => 0) 0 ((fun x => (loop i x).proj) ∘ Prod.fst)

/-- The strips across arcs with the coefficients `f` and the arcs on the lines of levels `e`. -/
def stripArcs (P : V × F → F) (f : Fin m → ℝ → V × ℝ) (e : Fin m → Bool → ℝ)
    (arc : Fin m → ℝ → FramedPoint F) (j : Fin m) : ℝ × ℝ → F × ℝ :=
  moved P (f j) (levelLine (e j false) (e j true)) 0 ((fun x => (arc j x).proj) ∘ Prod.fst)

/-- There are coefficients crossing any system of framed curves. -/
theorem exists_isCrossing [T2Space F] [CompactSpace F] (hP : IsMotion P)
    (hspan : ∀ x, IsSpanningAt P x) {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsMarkedCurves B loop arc) :
    ∃ fl f, IsCrossing o P loop arc fl f := by
  choose f hf hfe hfp using fun j => exists_acrossCoeff o hP hspan (h.smooth j) (h.arc_interior j)
    (h.end_boundary j) (h.transverse j) (h.independent j) (h.vertical j)
  choose fl hfl hflp hflpos using fun i => exists_periodicAcrossCoeff o hP hspan (h.loops.smooth i)
    (h.loops.periodic i) (h.loop_interior i) (h.loops.independent i)
  exact ⟨fl, f, hfl, hflp, hf, hfe, hflpos, hfp⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The map of the rectangle constant across a curve has no velocity across it. -/
theorem bandAcross_comp_fst {γ : ℝ → F × ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ γ (Icc 0 1)) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    bandAcross (γ ∘ Prod.fst) p = 0 := by
  have h := ((hγ _ hp.1).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp p
    (hasFDerivAt_fst (p := p)).hasFDerivWithinAt.hasMFDerivWithinAt
    (fun q (hq : q ∈ bandRect) => hq.1)
  exact (DFunLike.congr_fun (h.mfderivWithin (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt)
    ((0 : ℝ), (1 : ℝ))).trans (map_zero (mfderivWithin 𝓘(ℝ) thickeningModel γ (Icc 0 1) p.1))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The map of the strip constant across a closed curve has no velocity across it. -/
theorem loopAcross_comp_fst {γ : ℝ → F × ℝ} (hγ : ContMDiff 𝓘(ℝ) thickeningModel ∞ γ)
    (p : ℝ × ℝ) : loopAcross (γ ∘ Prod.fst) p = 0 := by
  have h := (hγ.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ) thickeningModel γ
    p.1).hasMFDerivAt.comp p (hasFDerivAt_fst (p := p)).hasMFDerivAt
  exact (DFunLike.congr_fun h.mfderiv ((0 : ℝ), (1 : ℝ))).trans
    (map_zero (mfderiv 𝓘(ℝ) thickeningModel γ p.1))

variable {o}

/-- The curves of a smooth family of systems as maps of the strips. -/
theorem isSmoothBandDeformation_comp_fst {loop : ℝ → Fin n → ℝ → FramedPoint F}
    {arc : ℝ → Fin m → ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ fun z : ℝ × ℝ => loop z.1 i z.2)
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => arc z.1 j z.2) (univ ×ˢ Icc 0 1)) :
    IsSmoothBandDeformation thickeningModel
      (fun u i => (fun x => (loop u i x).proj) ∘ Prod.fst)
      fun u j => (fun x => (arc u j x).proj) ∘ Prod.fst :=
  ⟨fun i => ((Bundle.contMDiff_proj _).comp (hΦ i)).comp
      (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff,
    fun j => ((Bundle.contMDiff_proj _).comp_contMDiffOn (hΨ j)).comp
      (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1))
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
      fun _ hq => ⟨trivial, hq.2.1⟩⟩

/-- **Strips along a family of systems of framed curves**, at any levels. -/
theorem isGermFamily_strips (hP : IsMotion P) {loop : ℝ → Fin n → ℝ → FramedPoint F}
    {arc : ℝ → Fin m → ℝ → FramedPoint F} (hT : ∀ u, IsMarkedCurves B (loop u) (arc u))
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ fun z : ℝ × ℝ => loop z.1 i z.2)
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => arc z.1 j z.2) (univ ×ˢ Icc 0 1))
    {fl : Fin n → ℝ → V × ℝ} {f : Fin m → ℝ → V × ℝ}
    (hc : ∀ u, IsCrossing o P (loop u) (arc u) fl f) {e : ℝ → Fin m → Bool → ℝ}
    (he : ∀ j b, ContDiff ℝ ∞ fun u => e u j b) (hem : ∀ u j b, e u j b ∈ Icc (-1 : ℝ) 1) :
    IsGermFamily B (fun u => stripLoops P fl (loop u)) (fun u => stripArcs P f (e u) (arc u))
      e loop arc := by
  refine isGermFamily_moved o hP hT (hc 0).loop_smooth (hc 0).periodic (hc 0).arc_smooth
    (hc 0).end_zero (fun u => (hc u).loop_pos) (fun u => (hc u).arc_pos)
    (k := fun _ => 0) contDiff_const (fun _ => left_mem_Icc.2 zero_le_one) he hem
    (isSmoothBandDeformation_comp_fst hΦ hΨ) (fun u i s x => ?_) (fun u j p hp hpe => ?bd)
    (fun u j p _ _ _ hpq _ => ?hor) (fun u i t => rfl) (fun u j t _ => rfl)
    (fun u i t => ⟨_, ?_, (hc u).loop_pos i t⟩) (fun u j t ht => ⟨_, ?_, (hc u).arc_pos j t ht⟩)
  case hor => simp [hpq]
  · simp only [comp_apply]
    rw [(hT u).loops.periodic i s]
  · obtain ⟨b, hb⟩ : ∃ b, endTime b = p.1 := by
      rcases hpe with h | h
      exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
    simp only [comp_apply, ← hb]
    exact TangleStack.mem_boundary_prod_real_iff.2 ((hT u).end_boundary j b)
  · rw [zero_smul]
    exact loopAcross_comp_fst ((Bundle.contMDiff_proj _).comp ((hT u).loops.smooth i)) _
  · rw [zero_smul]
    exact bandAcross_comp_fst ((Bundle.contMDiff_proj _).comp_contMDiffOn ((hT u).smooth j))
      ⟨ht, levelLine_mem (hem u j) ht⟩

/-- **Coefficients which cross one member of a family cross the nearby members.** -/
theorem eventually_isCrossing (hP : IsMotion P) {loop : ℝ → Fin n → ℝ → FramedPoint F}
    {arc : ℝ → Fin m → ℝ → FramedPoint F} (hT : ∀ u, IsMarkedCurves B (loop u) (arc u))
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ fun z : ℝ × ℝ => loop z.1 i z.2)
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => arc z.1 j z.2) (univ ×ˢ Icc 0 1))
    {fl : Fin n → ℝ → V × ℝ} {f : Fin m → ℝ → V × ℝ} {u₀ : ℝ}
    (hc : IsCrossing o P (loop u₀) (arc u₀) fl f) :
    ∀ᶠ u in 𝓝 u₀, IsCrossing o P (loop u) (arc u) fl f := by
  obtain ⟨hC, hA⟩ := isSmoothBandDeformation_comp_fst hΦ hΨ
  have hlift : Continuous fun z : (F × ℝ) × (V × ℝ) => liftVec P z.1 z.2 :=
    (contMDiff_liftVec hP).continuous
  have hq : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((z.1, z.2, 0) : ℝ × ℝ × ℝ) := by fun_prop
  have hvA : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun x => (arc u j x).proj) t =
      bandVel ((fun x => (arc u j x).proj) ∘ Prod.fst) (t, 0) := fun u j t ht => by
    have := arcVelocity_of_line (g := (fun x => (arc u j x).proj) ∘ Prod.fst)
      ((hA j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        (fun p hp => (⟨trivial, hp⟩ : (u, p) ∈ univ ×ˢ bandRect))) (e := fun _ => 0)
      (fun _ => by simp) (γ := fun x => (arc u j x).proj) (fun x _ => rfl) ht
    simpa [levelLine] using this
  have hvL : ∀ u i t, (curveVelocity thickeningModel (fun x => (loop u i x).proj) t : Vec3) =
      loopVel ((fun x => (loop u i x).proj) ∘ Prod.fst) (t, 0) := fun u i t =>
    curveVelocity_of_core ((hC i).comp (contDiff_const.prodMk contDiff_id).contMDiff)
      (fun _ => rfl) t
  have hL : ∀ i, ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc (0 : ℝ) 1, 0 < vol o (loop u i t).proj.1
      (loopVel ((fun x => (loop u i x).proj) ∘ Prod.fst) (t, 0))
      (pushVec P (loop u i t).proj.1 (fl i t).1, (fl i t).2) (loop u i t).vector := fun i => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have := eventually_vol_pos o (s := univ) (z := (u₀, t))
      (contMDiff_loopDir (C := fun u => (fun x => (loop u i x).proj) ∘ Prod.fst) (hC i) hq
        ((1 : ℝ), (0 : ℝ))).continuous.continuousWithinAt
      (B := fun z => liftVec P (loop z.1 i z.2).proj (fl i z.2))
      (hlift.comp (((Bundle.contMDiff_proj _).comp (hΦ i)).continuous.prodMk
        ((hc.loop_smooth i).continuous.comp continuous_snd))).continuousWithinAt
      (C := fun z => loop z.1 i z.2) (hΦ i).continuous.continuousWithinAt
      (fun _ _ => rfl) (fun _ _ => rfl) (by have h0 := hc.loop_pos i t; rw [hvL] at h0; exact h0)
    rwa [nhdsWithin_univ] at this
  have hR : ∀ j, ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc (0 : ℝ) 1, 0 < vol o (arc u j t).proj.1
      (arcVelocity (fun x => (arc u j x).proj) t)
      (pushVec P (arc u j t).proj.1 (f j t).1, (f j t).2) (arc u j t).vector := fun j => by
    refine (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun u t => t ∈ Icc (0 : ℝ) 1 → 0 < vol o (arc u j t).proj.1
        (arcVelocity (fun x => (arc u j x).proj) t)
        (pushVec P (arc u j t).proj.1 (f j t).1, (f j t).2) (arc u j t).vector)
      fun t ht => ?_).mono fun u hu t ht => hu t ht ht
    have hz : ((u₀, t) : ℝ × ℝ) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨trivial, ht⟩
    have := eventually_vol_pos o
      ((contMDiffOn_bandDir (A := fun u => (fun x => (arc u j x).proj) ∘ Prod.fst) (hA j)
          hq.contDiffOn
        (fun z (hz : z ∈ univ ×ˢ Icc (0 : ℝ) 1) => (⟨hz.2, by simp⟩ : (z.2, (0 : ℝ)) ∈ bandRect))
        ((1 : ℝ), (0 : ℝ))).continuousOn _ hz)
      (B := fun z : ℝ × ℝ => liftVec P (arc z.1 j z.2).proj (f j z.2))
      (hlift.continuousAt.comp_continuousWithinAt
        ((((Bundle.contMDiff_proj _).comp_contMDiffOn (hΨ j)).continuousOn.prodMk
          ((hc.arc_smooth j).continuous.comp continuous_snd).continuousOn) _ hz))
      (C := fun z => arc z.1 j z.2) ((hΨ j).continuousOn _ hz)
      (fun _ _ => rfl) (fun _ _ => rfl)
          (by have h0 := hc.arc_pos j t ht; rw [hvA u₀ j t ht] at h0; exact h0)
    filter_upwards [eventually_nhdsWithin_iff.1 this] with z hz' ht'
    rw [hvA z.1 j z.2 ht']
    exact hz' ⟨trivial, ht'⟩
  filter_upwards [eventually_all.2 hL, eventually_all.2 hR] with u hLu hRu
  refine ⟨hc.loop_smooth, hc.periodic, hc.arc_smooth, hc.end_zero, fun i t => ?_, hRu⟩
  rw [hvL u i t]
  have hG : ∀ s x, ((fun y => (loop u i y).proj) ∘ Prod.fst) ((s + 1, x) : ℝ × ℝ) =
      ((fun y => (loop u i y).proj) ∘ Prod.fst) ((s, x) : ℝ × ℝ) := fun s x => by
    simp only [comp_apply, (hT u).loops.periodic i s]
  have hp : Periodic (fun y => 0 < vol o (loop u i y).proj.1
      (loopVel ((fun x => (loop u i x).proj) ∘ Prod.fst) (y, 0))
      (pushVec P (loop u i y).proj.1 (fl i y).1, (fl i y).2) (loop u i y).vector) 1 := fun y => by
    simp only [(hT u).loops.periodic i y, hc.periodic i y]
    rw [show loopVel ((fun x => (loop u i x).proj) ∘ Prod.fst) (y + 1, 0) =
      loopVel ((fun x => (loop u i x).proj) ∘ Prod.fst) (y, 0) from
      mfderiv_band_add_one ((hC i).comp (contDiff_const.prodMk contDiff_id).contMDiff) hG
        (y, 0) _]
  obtain ⟨k, hk, e⟩ := hp.exists_mem_Ico₀ one_pos t
  exact e ▸ hLu i k (Ico_subset_Icc_self hk)

end Skein.MarkedBridge
