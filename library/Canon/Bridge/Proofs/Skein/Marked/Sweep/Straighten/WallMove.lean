/-
Tangles moved by maps of the thickened surface that fix the wall.
-/
import Canon.Bridge.Proofs.Skein.Marked.CurveReparam
import Canon.Bridge.Proofs.Skein.Marked.Lift
import Canon.Bridge.Proofs.Skein.Marked.TangleMove
import Canon.Lemmas.Manifold.BoundaryLevelSet

/-!
# Moves which fix the wall

An injective immersion of the thickened surface into itself which fixes every point over the
boundary keeps, at such a point, every vector tangent to the wall, so it keeps upward framings
and transversality.  So it carries tangles to tangles, also with changed parameters of the arcs,
and a smooth family of such maps which starts at the identity gives an isotopy.

## Main definitions and results

* `Skein.MarkedBridge.IsWallMove`: such a map.
* `Skein.MarkedBridge.isIsotopic_of_wallMove`: the isotopy.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- An injective immersion of the thickened surface which keeps the interior and the heights in
the open unit interval and fixes the wall. -/
structure IsWallMove (G : F × ℝ → F × ℝ) : Prop where
  smooth : ContMDiff thickeningModel thickeningModel ∞ G
  injective : Injective G
  immersive : ∀ z, Injective (mfderiv thickeningModel thickeningModel G z)
  interior : ∀ z, (𝓡∂ 2).IsInteriorPoint z.1 → (𝓡∂ 2).IsInteriorPoint (G z).1
  height : ∀ z, z.2 ∈ Ioo (0 : ℝ) 1 → (G z).2 ∈ Ioo (0 : ℝ) 1
  fix : ∀ z, (𝓡∂ 2).IsBoundaryPoint z.1 → G z = z

variable {G : F × ℝ → F × ℝ}

/-- A move fixes the vectors tangent to the wall. -/
theorem IsWallMove.mfderiv_tangent (hG : IsWallMove G) {z : F × ℝ}
    (hz : (𝓡∂ 2).IsBoundaryPoint z.1) {v : EuclideanSpace ℝ (Fin 2) × ℝ} (hv : v.1 0 = 0) :
    (mfderiv thickeningModel thickeningModel G z v : EuclideanSpace ℝ (Fin 2) × ℝ) = v := by
  set e := extChartAt thickeningModel z
  have he : e = (extChartAt (𝓡∂ 2) z.1).prod (extChartAt 𝓘(ℝ) z.2) := extChartAt_prod z
  set u := e z
  have hu0 : u.1 0 = 0 := by
    simp only [u, he, PartialEquiv.prod_coe]
    exact (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ _)).1 hz
  have hd := ((hG.smooth z).mdifferentiableAt (by simp)).hasMFDerivAt.2
  set L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    mfderiv thickeningModel thickeningModel G z
  set f := writtenInExtChartAt thickeningModel thickeningModel z G
  have hd' : HasFDerivWithinAt f L (range thickeningModel) u := hd
  have hrange : ∀ t : ℝ, u + t • v ∈ range thickeningModel := fun t => by
    rw [ModelWithCorners.range_prod]
    refine ⟨?_, by simp⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ (u.1 + t • v.1) 0
    rw [PiLp.add_apply, PiLp.smul_apply, hv, smul_zero, add_zero, hu0]
  have hline0 : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hline : HasDerivWithinAt (fun t : ℝ => u + t • v) v univ 0 := hline0.hasDerivWithinAt
  have hd0 : HasFDerivWithinAt f L (range thickeningModel) (u + (0 : ℝ) • v) := by simpa using hd'
  have h1 := hd0.comp_hasDerivWithinAt (0 : ℝ) hline fun t _ => hrange t
  rw [hasDerivWithinAt_univ] at h1
  have ht : Tendsto (fun t : ℝ => u + t • v) (𝓝 0) (𝓝[range thickeningModel] u) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using
          (tendsto_const_nhds (x := u)).add ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v),
        Eventually.of_forall hrange⟩
  have hev : (fun t : ℝ => f (u + t • v)) =ᶠ[𝓝 0] fun t => u + t • v := by
    filter_upwards [ht.eventually (extChartAt_target_mem_nhdsWithin z)] with t htt
    have hsrc : (e.symm (u + t • v)) ∈ e.source := e.map_target htt
    have hright : e (e.symm (u + t • v)) = u + t • v := e.right_inv htt
    have hs1 : (e.symm (u + t • v)).1 ∈ (chartAt (EuclideanHalfSpace 2) z.1).source := by
      have := hsrc
      rw [he, PartialEquiv.prod_source, extChartAt_source] at this
      exact this.1
    have hbd : (𝓡∂ 2).IsBoundaryPoint (e.symm (u + t • v)).1 := by
      rw [Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hs1]
      have h2 : (extChartAt (𝓡∂ 2) z.1) (e.symm (u + t • v)).1 = (u + t • v).1 := by
        conv_rhs => rw [← hright, he]
        rfl
      rw [h2, Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, hv, smul_zero,
        add_zero, hu0]
    show extChartAt thickeningModel (G z) (G (e.symm (u + t • v))) = _
    rw [hG.fix z hz, hG.fix _ hbd]
    exact hright
  exact h1.unique (hline0.congr_of_eventuallyEq hev)

/-- A move fixes the framed point over an end whose vector is tangent to the wall. -/
theorem IsWallMove.tangentMap_eq (hG : IsWallMove G) {q : FramedPoint F}
    (hz : (𝓡∂ 2).IsBoundaryPoint q.proj.1) (hv : (q.2 : EuclideanSpace ℝ (Fin 2) × ℝ).1 0 = 0) :
    tangentMap thickeningModel thickeningModel G q = q :=
  framedPoint_ext (hG.fix _ hz) (hG.mfderiv_tangent hz hv)

/-- The framed points over the ends are fixed. -/
theorem IsWallMove.tangentMap_endPoint (hG : IsWallMove G) (T : Tangle F) (p : T.End) :
    tangentMap thickeningModel thickeningModel G (T.endPoint p) = T.endPoint p := by
  refine hG.tangentMap_eq (T.isTangleBand.end_boundary p.1 p.2) ?_
  obtain ⟨c, -, hc⟩ := T.isTangleBand.vertical p.1 p.2
  have hc' : ((T.endPoint p).2 : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, c) := hc
  rw [hc']
  rfl

/-- The moved curves of a tangle form a tangle. -/
theorem IsWallMove.isTangleBand (hG : IsWallMove G) (T : Tangle F) : IsTangleBand
    (fun i t => tangentMap thickeningModel thickeningModel G (T.loop i t))
    (fun i t => tangentMap thickeningModel thickeningModel G (T.arc i t)) := by
  have hb := T.isTangleBand
  have hd : ∀ {z}, MDifferentiableAt thickeningModel thickeningModel G z := fun {z} =>
    hG.smooth.mdifferentiableAt (by simp)
  have hcurve : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun u => (T.arc i u).proj) (Icc 0 1) t :=
    fun i t ht => (T.contMDiffOn_arcCurve i t ht).mdifferentiableWithinAt (by simp)
  have hp : ∀ i b, tangentMap thickeningModel thickeningModel G (T.arc i (endTime b)) =
      T.arc i (endTime b) := fun i b => hG.tangentMap_endPoint T (i, b)
  have hlin : ∀ {z : F × ℝ} {v w : EuclideanSpace ℝ (Fin 2) × ℝ},
      LinearIndependent ℝ ![v, w] →
      LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
        ![mfderiv thickeningModel thickeningModel G z v,
          mfderiv thickeningModel thickeningModel G z w] := by
    intro z v w h
    refine LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 h a b (hG.immersive z ?_)
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_smul _ a _) (map_smul _ b _)).trans
      (hab.trans (map_zero _).symm))
  have hv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (G ∘ fun u => (T.arc i u).proj) t =
      mfderiv thickeningModel thickeningModel G (T.arc i t).proj
        (arcVelocity (fun u => (T.arc i u).proj) t) := fun i t ht => by
    rw [arcVelocity, mfderiv_comp_mfderivWithin t hd (hcurve i t ht)
      ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
    rfl
  refine
    { loops :=
        { smooth := fun i => (hG.smooth.contMDiff_tangentMap (by simp)).comp (hb.loops.smooth i)
          periodic := fun i t => congrArg (tangentMap thickeningModel thickeningModel G)
            (hb.loops.periodic i t)
          injective := fun i j s t h => hb.loops.injective i j s t (hG.injective h)
          independent := fun i t => ?_ }
      smooth := fun i =>
        (hG.smooth.contMDiff_tangentMap (by simp)).comp_contMDiffOn (hb.smooth i)
      injective := fun i j s hs t ht h => hb.injective i j s hs t ht (hG.injective h)
      disjoint := fun i j s t ht h => hb.disjoint i j s t ht (hG.injective h)
      loop_height := fun i t => hG.height _ (hb.loop_height i t)
      arc_height := fun i t ht => hG.height _ (hb.arc_height i t ht)
      loop_interior := fun i t => hG.interior _ (hb.loop_interior i t)
      arc_interior := fun i t ht => hG.interior _ (hb.arc_interior i t ht)
      end_boundary := fun i b => by rw [hp i b]; exact hb.end_boundary i b
      transverse := fun i b => ?_
      independent := fun i t ht => ?_
      vertical := fun i b => by rw [hp i b]; exact hb.vertical i b
      heights_ne := fun p q hpq => by
        rw [hp p.1 p.2, hp q.1 q.2]
        exact hb.heights_ne p q hpq }
  · have hv' : curveVelocity thickeningModel (G ∘ fun u => (T.loop i u).proj) t =
        mfderiv thickeningModel thickeningModel G (T.loop i t).proj
          (curveVelocity thickeningModel (fun u => (T.loop i u).proj) t) := by
      rw [curveVelocity, mfderiv_comp t hd
        ((hb.loops.contMDiff_proj i).mdifferentiableAt (by simp))]
      rfl
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
      ![curveVelocity thickeningModel (G ∘ fun u => (T.loop i u).proj) t,
        mfderiv thickeningModel thickeningModel G (T.loop i t).proj (T.loop i t).2]
    rw [hv']
    exact hlin (hb.loops.independent i t)
  · set v : EuclideanSpace ℝ (Fin 2) × ℝ :=
      arcVelocity (fun u => (T.arc i u).proj) (endTime b)
    set w : EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv thickeningModel thickeningModel G (T.arc i (endTime b)).proj v
    have hw : (arcVelocity (G ∘ fun u => (T.arc i u).proj) (endTime b) :
        EuclideanSpace ℝ (Fin 2) × ℝ) = w := hv i _ (endTime_mem b)
    show (arcVelocity (G ∘ fun u => (T.arc i u).proj) (endTime b) :
      EuclideanSpace ℝ (Fin 2) × ℝ).1 0 ≠ 0
    rw [hw]
    intro h0
    have he := hG.immersive _ (hG.mfderiv_tangent (hb.end_boundary i b) h0)
    have he' : w = v := he
    rw [he'] at h0
    exact hb.transverse i b h0
  · show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
      ![arcVelocity (G ∘ fun u => (T.arc i u).proj) t,
        mfderiv thickeningModel thickeningModel G (T.arc i t).proj (T.arc i t).2]
    rw [hv i t ht]
    exact hlin (hb.independent i t ht)

/-- Changes of parameters keep a tangle. -/
theorem isTangleBand_arcParameter [T2Space F] (T : Tangle F) {θ : Fin T.numArcs → ℝ → ℝ}
    (hθ : ∀ i, IsArcParameter (θ i)) : IsTangleBand T.loop fun i t => T.arc i (θ i t) :=
  T.isTangleBand_reparam T.isTangleBand.loops (fun i t => mem_iUnion.2 ⟨i, t, rfl⟩)
    (σ := id) injective_id (v := θ) (fun i => (hθ i).contDiff.contDiffOn)
    (fun i => (hθ i).mapsTo) (fun i => (hθ i).strictMono.injective.injOn)
    (r := fun _ => false) (fun i b => by simpa using (hθ i).map_endTime b) fun i t ht => by
      rw [((hθ i).contDiff.differentiable (by simp) t).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact ((hθ i).deriv_pos t).ne'

/-- **A family of moves with a change of the parameters gives an isotopy.** -/
theorem isIsotopic_of_wallMove [T2Space F] (α : Canon.Skein.StatedTangle F) {G : ℝ → F × ℝ → F × ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun p : ℝ × (F × ℝ) => G p.1 p.2)
    (h0 : ∀ z, G 0 z = z) (hm : ∀ s, IsWallMove (G s)) {θ : Fin α.numArcs → ℝ → ℝ}
    (hθ : ∀ i, IsArcParameter (θ i)) :
    ∃ hb : IsTangleBand
        (fun i t => tangentMap thickeningModel thickeningModel (G 1) (α.loop i t))
        (fun i t => tangentMap thickeningModel thickeningModel (G 1) (α.arc i (θ i t))),
      α.IsIsotopic ⟨⟨α.numLoops, α.numArcs, _, _, hb⟩, α.state⟩ := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let mix : Fin α.numArcs → ℝ → ℝ → ℝ := fun i s t => (1 - σ s) * t + σ s * θ i t
  have hmix : ∀ i s, IsArcParameter (mix i s) := fun i s => (hθ i).mix (hσ s)
  have hband : ∀ s, IsTangleBand
      (fun i t => tangentMap thickeningModel thickeningModel (G (σ s)) (α.loop i t))
      (fun i t => tangentMap thickeningModel thickeningModel (G (σ s)) (α.arc i (mix i s t))) :=
    fun s => (hm (σ s)).isTangleBand
      ⟨α.numLoops, α.numArcs, _, _, isTangleBand_arcParameter α.toTangle fun i => hmix i s⟩
  have h1 : σ 1 = 1 := Real.smoothTransition.one
  have h0' : σ 0 = 0 := Real.smoothTransition.zero
  have hb := hband 1
  simp only [mix, h1, sub_self, zero_mul, zero_add, one_mul] at hb
  have hfam := contMDiff_tangentMap_family hG
  have hid : ∀ z, tangentMap thickeningModel thickeningModel (G 0) z = z := fun z => by
    rw [show G 0 = id from funext h0, tangentMap_id]
    rfl
  have hσc : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine ⟨hb, .rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun i p => tangentMap thickeningModel thickeningModel (G (σ p.1)) (α.loop i p.2),
    fun i p => tangentMap thickeningModel thickeningModel (G (σ p.1)) (α.arc i (mix i p.1 p.2)),
    fun i => hfam.comp (hσc.contMDiff.prodMk
      ((α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff)),
    fun i => hfam.comp_contMDiffOn (hσc.contMDiff.contMDiffOn.prodMk
      ((α.isTangleBand.smooth i).comp (((contDiff_const.sub hσc).mul contDiff_snd).add
        (hσc.mul ((hθ i).contDiff.comp contDiff_snd))).contMDiff.contMDiffOn
          fun p hp => (hmix i p.1).mapsTo hp.2)),
    hband, fun i t => by simp only [h0', hid], fun i t _ => by simp [mix, h0', hid],
    fun i t => by simp [h1], fun i t _ => by simp [mix, h1]⟩, fun i b => by simp⟩⟩

end Skein.MarkedBridge
