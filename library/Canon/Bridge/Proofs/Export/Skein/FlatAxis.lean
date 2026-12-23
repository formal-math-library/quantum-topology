import Canon.Bridge.Proofs.Skein.Marked.ClassEquiv
import Canon.Bridge.Proofs.Skein.Marked.Normal
import Canon.Bridge.Proofs.Skein.Marked.VerticalAxis

/-!
# The vertical axis of a flat link

If the rectangles of a parametrised link are flat and its annuli are flat along their cores, the
rectangles are good and the cores with the upward vector are an axis, so the tangle of the class
is the vertical tangle over the projected cores.

## Main results

* `Export.isGoodParam_of_isFlatBand`, `Export.isAxis_vertical`.
* `Export.exists_verticalTangle`: the vertical tangle of the class of a flat link.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge MarkedCurves
open scoped Manifold ContDiff Topology

namespace Export

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ}

/-- An annulus is flat along its core: there the projection to the surface is an immersion. -/
def IsFlatCore (g : ℝ × ℝ → F × ℝ) : Prop :=
  ∀ t, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) (t, (0 : ℝ)))

/-- A flat rectangle with horizontal ends is good. -/
theorem isGood_of_isFlatBand (o : ManifoldOrientation (𝓡∂ 2) F) {g : ℝ × ℝ → F × ℝ}
    (hg : IsRectBand (𝓡∂ 2) g)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (g p).2 = (g q).2)
    (hf : IsFlatBand (𝓡∂ 2) g) : IsGood g := fun p hp he h0 => by
  refine vol_up_ne_zero_of_isFlatBand o hg hf hp ?_
  rw [vol_up, SmoothDisc.cross, h0, (bandAcross_end hg hh hp he).1, zero_mul, mul_zero, sub_zero,
    mul_zero]

/-- A link with flat rectangles has good rectangles. -/
theorem isGoodParam_of_isFlatBand (o : ManifoldOrientation (𝓡∂ 2) F)
    (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (hf : ∀ j, IsFlatBand (𝓡∂ 2) (a j)) :
    IsGoodParam B c a :=
  ⟨h, fun j => isGood_of_isFlatBand o (isRectBand_of_param h j) (h.2.1 j) (hf j)⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Where the projection is an immersion the upward vector completes the two velocities to a
frame. -/
theorem linearIndependent_up_of_isFlatCore {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g) (hf : IsFlatCore g) (t : ℝ) :
    LinearIndependent ℝ ![loopVel g (t, 0), loopAcross g (t, 0), ((0, 1) : Vec3)] := by
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) (t, (0 : ℝ))
  set G : ℝ × ℝ →L[ℝ] Vec3 := mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g (t, (0 : ℝ))
  have hd : ∀ v, D v = (G v).1 := fun v => by
    have hc := mfderiv_comp (t, (0 : ℝ)) (g := Prod.fst) (f := g) mdifferentiableAt_fst
      (hg.mdifferentiableAt (by simp))
    rw [mfderiv_fst] at hc
    exact DFunLike.congr_fun hc v
  refine Fintype.linearIndependent_iff.2 fun k hk => ?_
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk
  change k 0 • G (1, 0) + k 1 • G (0, 1) + k 2 • ((0, 1) : Vec3) = 0 at hk
  rw [← map_smul, ← map_smul, ← map_add] at hk
  have hv : k 0 • ((1 : ℝ), (0 : ℝ)) + k 1 • ((0 : ℝ), (1 : ℝ)) = 0 := by
    refine hf t ((hd _).trans ?_ |>.trans (map_zero D).symm)
    simpa using congrArg Prod.fst hk
  have h01 : k 0 = 0 ∧ k 1 = 0 := by simpa using hv
  have h2 : k 2 = 0 := by
    rw [hv, map_zero] at hk
    simpa using congrArg Prod.snd hk
  intro i
  fin_cases i
  exacts [h01.1, h01.2, h2]

/-- **The upward vector along the cores of a flat link is an axis.** -/
theorem isAxis_vertical (o : ManifoldOrientation (𝓡∂ 2) F)
    (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (hf : ∀ j, IsFlatBand (𝓡∂ 2) (a j))
    (hfl : ∀ i, IsFlatCore (c i)) :
    IsAxis B c a (fun i t => ⟨c i (t, 0), ((0, 1) : Vec3)⟩)
      fun j t => ⟨a j (t, coreLevel B (a j) t), ((0, 1) : Vec3)⟩ := by
  have hmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (t, coreLevel B (a j) t) ∈ bandRect :=
    fun j t ht => ⟨ht, coreLevel_mem h j ht⟩
  refine isAxis_of_fields (isGoodParam_of_isFlatBand o h hf) ?_ (fun i t => rfl)
    (fun i t => rfl) ?_ (fun j t _ => rfl) ?_
  · intro i
    have hc : ContMDiff 𝓘(ℝ) thickeningModel ∞ fun t : ℝ => c i (t, 0) :=
      (h.1.1.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff
    rw [← contMDiffOn_univ]
    exact contMDiffOn_vertPoint (contMDiff_fst.comp hc).contMDiffOn
      (contMDiff_snd.comp hc).contMDiffOn contMDiffOn_const
  · exact fun i t => linearIndependent_up_of_isFlatCore (h.1.1.1 i) (hfl i) t
  · refine fun j => ⟨?_, fun t ht => ?_, fun b => ⟨1, one_pos, rfl⟩⟩
    · exact (contMDiffOn_up (h.1.2.1 j)).comp
        (contDiff_id.prodMk (contDiff_coreLevel (a j))).contMDiff.contMDiffOn (hmem j)
    · exact linearIndependent_of_vol_ne_zero o
        (vol_up_ne_zero_of_isFlatBand o (isRectBand_of_param h j) (hf j) (hmem j t ht))

/-- **The vertical tangle of the class of a flat link.**  When `B` is dual to the marked points
the class of a flat link is that of a vertical tangle over the projections of its cores, with
ends over `B`. -/
theorem exists_verticalTangle {S : Canon.MarkedSurface} {B : Set S.carrier} (hB : IsDual S B)
    {c : Fin n → ℝ × ℝ → S.carrier × ℝ} {a : Fin m → ℝ × ℝ → S.carrier × ℝ}
    (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (hf : ∀ j, IsFlatBand (𝓡∂ 2) (a j))
    (hfl : ∀ i, IsFlatCore (c i)) (L : MarkedLink (𝓡∂ 2) B) (hL : L.1 = bandSystemSet c a) :
    ∃ (loop : Fin n → ℝ → FramedPoint S.punctured) (arc : Fin m → ℝ → FramedPoint S.punctured)
      (hT : IsTangleBand loop arc),
      let α : Canon.Skein.StatedTangle S.punctured := ⟨⟨n, m, loop, arc, hT⟩, fun _ => 1⟩
      (∃ hα : S.IsLink α, classEquiv hB (MarkedLinkClass.mk L) =
        .op ⟨TangleClass.mk α, Submonoid.subset_closure ⟨α, hα, rfl⟩⟩) ∧
      EndsOver S B α ∧ α.toTangle.IsVertical ∧
      (∀ i t, ((loop i t).proj.1 : S.carrier) = (c i (t, 0)).1) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
        ((arc j t).proj.1 : S.carrier) = (a j (t, coreLevel B (a j) t)).1 := by
  have hT := isAxis_vertical S.orientation h hf hfl
  let T : MarkedCurves S.carrier B := ⟨n, m, _, _, hT.1⟩
  have hl := inclPoint_lowerLoop hB T
  have ha := fun i t ht => inclPoint_lowerArc hB T i (t := t) ht
  refine ⟨lowerLoop hB T, lowerArc hB T, (T.toTangle hB).isTangleBand,
    ⟨isLink_toTangle hB T, ?_⟩, endsOver_toTangle hB T, ⟨fun i t => ?_, fun i t ht => ?_⟩,
    fun i t => ?_, fun j t ht => ?_⟩
  · rw [classEquiv_mk hB (isGoodParam_of_isFlatBand S.orientation h hf) hL hT]
    exact congrArg MulOpposite.op (Subtype.ext (coe_lowerClass_mk hB T))
  · exact ⟨squashSpeed (T.loop i t).proj.2, squashSpeed_pos _,
      (congrArg FramedPoint.vector (hl i t)).trans (Prod.ext rfl (mul_one _))⟩
  · exact ⟨squashSpeed (T.arc i t).proj.2, squashSpeed_pos _,
      (congrArg FramedPoint.vector (ha i t ht)).trans (Prod.ext rfl (mul_one _))⟩
  · exact congrArg (fun q : FramedPoint S.carrier => q.proj.1) (hl i t)
  · exact congrArg (fun q : FramedPoint S.carrier => q.proj.1) (ha j t ht)

end Export

end
