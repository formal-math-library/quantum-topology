/-
Tangles moved by maps of the thickened surface that rest near their ends.
-/
import Canon.Bridge.Proofs.Skein.Marked.Setting
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily

/-!
# Moving tangles away from their ends

A map of the thickened surface that is injective and immersive on a tangle and rests near its ends
carries it to a tangle.  A smooth family of such maps gives an isotopy to every tangle with the
moved framed points and the same signed ends.

## Main results

* `Skein.MarkedBridge.IsMove.isTangleBand`: the moved curves form a tangle.
* `Skein.MarkedBridge.isIsotopic_of_move`: a family of moves gives an isotopy.
* `Skein.MarkedBridge.isPinnedStep_tangle_of_move`: it is pinned when the ends lie over chosen
  points.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A map of the thickened surface that is injective and immersive on the tangle, keeps it in the
interior and within the heights and rests near the ends. -/
structure IsMove (T : Tangle F) (G : F × ℝ → F × ℝ) : Prop where
  smooth : ContMDiff thickeningModel thickeningModel ∞ G
  injOn : InjOn G T.image
  immersive : ∀ z ∈ T.image, Injective (mfderiv thickeningModel thickeningModel G z)
  interior : ∀ z ∈ T.image, (𝓡∂ 2).IsInteriorPoint z.1 → (𝓡∂ 2).IsInteriorPoint (G z).1
  height : ∀ z ∈ T.image, (G z).2 ∈ Ioo (0 : ℝ) 1
  rest : ∀ p : T.End, G =ᶠ[𝓝 (T.endPoint p).proj] id

variable {T : Tangle F} {G : F × ℝ → F × ℝ}

/-- The moved framed point over an end is the end. -/
theorem IsMove.tangentMap_endPoint (hG : IsMove T G) (p : T.End) :
    tangentMap thickeningModel thickeningModel G (T.endPoint p) = T.endPoint p := by
  rw [tangentMap, (hG.rest p).mfderiv_eq, (hG.rest p).self_of_nhds, mfderiv_id]
  rfl

/-- The moved curves of a tangle form a tangle. -/
theorem IsMove.isTangleBand (hG : IsMove T G) : IsTangleBand
    (fun i t => tangentMap thickeningModel thickeningModel G (T.loop i t))
    (fun i t => tangentMap thickeningModel thickeningModel G (T.arc i t)) := by
  have hb := T.isTangleBand
  have hl : ∀ i t, (T.loop i t).proj ∈ T.image := fun i t =>
    mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩))
  have ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).proj ∈ T.image := fun i t ht =>
    mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩))
  have hd : ∀ {z}, MDifferentiableAt thickeningModel thickeningModel G z := fun {z} =>
    hG.smooth.mdifferentiableAt (by simp)
  have hcurve : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun u => (T.arc i u).proj) (Icc 0 1) t :=
    fun i t ht => (T.contMDiffOn_arcCurve i t ht).mdifferentiableWithinAt (by simp)
  have hp : ∀ i b, tangentMap thickeningModel thickeningModel G (T.arc i (endTime b)) =
      T.arc i (endTime b) := fun i b => hG.tangentMap_endPoint (i, b)
  have hlin : ∀ {z : F × ℝ} {v w : EuclideanSpace ℝ (Fin 2) × ℝ}, z ∈ T.image →
      LinearIndependent ℝ ![v, w] →
      LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
        ![mfderiv thickeningModel thickeningModel G z v,
          mfderiv thickeningModel thickeningModel G z w] := by
    intro z v w hz h
    refine LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 h a b (hG.immersive z hz ?_)
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_smul _ a _) (map_smul _ b _)).trans
      (hab.trans (map_zero _).symm))
  refine
    { loops :=
        { smooth := fun i => (hG.smooth.contMDiff_tangentMap (by simp)).comp (hb.loops.smooth i)
          periodic := fun i t => congrArg (tangentMap thickeningModel thickeningModel G)
            (hb.loops.periodic i t)
          injective := fun i j s t h =>
            hb.loops.injective i j s t (hG.injOn (hl i s) (hl j t) h)
          independent := fun i t => ?_ }
      smooth := fun i =>
        (hG.smooth.contMDiff_tangentMap (by simp)).comp_contMDiffOn (hb.smooth i)
      injective := fun i j s hs t ht h =>
        hb.injective i j s hs t ht (hG.injOn (ha i s hs) (ha j t ht) h)
      disjoint := fun i j s t ht h => hb.disjoint i j s t ht (hG.injOn (hl i s) (ha j t ht) h)
      loop_height := fun i t => hG.height _ (hl i t)
      arc_height := fun i t ht => hG.height _ (ha i t ht)
      loop_interior := fun i t => hG.interior _ (hl i t) (hb.loop_interior i t)
      arc_interior := fun i t ht =>
        hG.interior _ (ha i t (Ioo_subset_Icc_self ht)) (hb.arc_interior i t ht)
      end_boundary := fun i b => by rw [hp i b]; exact hb.end_boundary i b
      transverse := fun i b => ?_
      independent := fun i t ht => ?_
      vertical := fun i b => by rw [hp i b]; exact hb.vertical i b
      heights_ne := fun p q hpq => by
        rw [hp p.1 p.2, hp q.1 q.2]
        exact hb.heights_ne p q hpq }
  · have hv : curveVelocity thickeningModel (G ∘ fun u => (T.loop i u).proj) t =
        mfderiv thickeningModel thickeningModel G (T.loop i t).proj
          (curveVelocity thickeningModel (fun u => (T.loop i u).proj) t) := by
      rw [curveVelocity, mfderiv_comp t hd
        ((hb.loops.contMDiff_proj i).mdifferentiableAt (by simp))]
      rfl
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
      ![curveVelocity thickeningModel (G ∘ fun u => (T.loop i u).proj) t,
        mfderiv thickeningModel thickeningModel G (T.loop i t).proj (T.loop i t).2]
    rw [hv]
    exact hlin (hl i t) (hb.loops.independent i t)
  · have hc : (G ∘ fun u => (T.arc i u).proj) =ᶠ[𝓝[Icc 0 1] (endTime b)]
        fun u => (T.arc i u).proj :=
      (hG.rest (i, b)).comp_tendsto (hcurve i _ (endTime_mem b)).continuousWithinAt.tendsto
    show (mfderivWithin 𝓘(ℝ) thickeningModel (G ∘ fun u => (T.arc i u).proj) (Icc 0 1)
      (endTime b) (1 : ℝ)).1 0 ≠ 0
    rw [hc.mfderivWithin_eq (hG.rest (i, b)).self_of_nhds]
    exact hb.transverse i b
  · have hv : arcVelocity (G ∘ fun u => (T.arc i u).proj) t =
        mfderiv thickeningModel thickeningModel G (T.arc i t).proj
          (arcVelocity (fun u => (T.arc i u).proj) t) := by
      rw [arcVelocity, mfderiv_comp_mfderivWithin t hd (hcurve i t ht)
        ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
      rfl
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × ℝ)
      ![arcVelocity (G ∘ fun u => (T.arc i u).proj) t,
        mfderiv thickeningModel thickeningModel G (T.arc i t).proj (T.arc i t).2]
    rw [hv]
    exact hlin (ha i t ht) (hb.independent i t ht)

/-- The moved tangle, with the same states. -/
def IsMove.tangle {α : StatedTangle F} (hG : IsMove α.toTangle G) : StatedTangle F where
  numLoops := α.numLoops
  numArcs := α.numArcs
  loop i t := tangentMap thickeningModel thickeningModel G (α.loop i t)
  arc i t := tangentMap thickeningModel thickeningModel G (α.arc i t)
  isTangleBand := hG.isTangleBand
  state := α.state

/-- The framed points of the moved tangle. -/
theorem IsMove.support_tangle {α : StatedTangle F} (hG : IsMove α.toTangle G) :
    hG.tangle.support = tangentMap thickeningModel thickeningModel G '' α.support := by
  simp only [Tangle.support, image_union, image_iUnion, ← range_comp, image_image]
  rfl

/-- The moved tangle has the same signed ends. -/
theorem IsMove.statedEnds_tangle {α : StatedTangle F} (hG : IsMove α.toTangle G) :
    hG.tangle.statedEnds = α.statedEnds :=
  congrArg range (funext fun p => Prod.ext (congrArg (·.proj) (hG.tangentMap_endPoint p)) rfl)

/-- The families of loops and of arcs of a family of moves are smooth. -/
theorem contMDiff_moveFamily {G : ℝ → F × ℝ → F × ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun p : ℝ × (F × ℝ) => G p.1 p.2) (T : Tangle F) :
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ fun p : ℝ × ℝ =>
      tangentMap thickeningModel thickeningModel (G p.1) (T.loop i p.2)) ∧
    ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun p : ℝ × ℝ => tangentMap thickeningModel thickeningModel (G p.1) (T.arc i p.2))
      (univ ×ˢ Icc 0 1) := by
  have hfam := contMDiff_tangentMap_family hG
  exact ⟨fun i => hfam.comp (contDiff_fst.contMDiff.prodMk
      ((T.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff)),
    fun i => hfam.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((T.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The moves of a family at time zero change nothing. -/
theorem tangentMap_move_zero {G : ℝ → F × ℝ → F × ℝ} (h0 : ∀ z, G 0 z = z) (z : FramedPoint F) :
    tangentMap thickeningModel thickeningModel (G 0) z = z := by
  rw [show G 0 = id from funext h0, tangentMap_id]
  rfl

/-- The tangle moved to time one is isotopic to the tangle. -/
theorem isIsotopic_tangle_of_move {α : StatedTangle F} {G : ℝ → F × ℝ → F × ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun p : ℝ × (F × ℝ) => G p.1 p.2)
    (h0 : ∀ z, G 0 z = z) (hm : ∀ s, IsMove α.toTangle (G s)) :
    α.IsIsotopic (hm 1).tangle :=
  .rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun i p => tangentMap thickeningModel thickeningModel (G p.1) (α.loop i p.2),
    fun i p => tangentMap thickeningModel thickeningModel (G p.1) (α.arc i p.2),
    (contMDiff_moveFamily hG α.toTangle).1, (contMDiff_moveFamily hG α.toTangle).2,
    fun s => (hm s).isTangleBand, fun i t => tangentMap_move_zero h0 _,
    fun i t _ => tangentMap_move_zero h0 _, fun i t => rfl,
    fun i t _ => rfl⟩, fun i b => by cases b <;> rfl⟩

/-- **A family of moves gives an isotopy** to every tangle with the moved framed points and the
same signed ends. -/
theorem isIsotopic_of_move [T2Space F] {α β : StatedTangle F} {G : ℝ → F × ℝ → F × ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun p : ℝ × (F × ℝ) => G p.1 p.2)
    (h0 : ∀ z, G 0 z = z) (hm : ∀ s, IsMove α.toTangle (G s))
    (hsupp : β.support = tangentMap thickeningModel thickeningModel (G 1) '' α.support)
    (hends : β.statedEnds = α.statedEnds) : α.IsIsotopic β :=
  .trans _ (hm 1).tangle _ (isIsotopic_tangle_of_move hG h0 hm)
    (StatedTangle.isIsotopic_of_statedEnds_eq ((hm 1).support_tangle.trans hsupp.symm)
      ((hm 1).statedEnds_tangle.trans hends.symm))

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- A family of moves keeps the ends over the chosen points and is a pinned step. -/
theorem isPinnedStep_tangle_of_move {α : StatedTangle S.punctured}
    {G : ℝ → S.punctured × ℝ → S.punctured × ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun p : ℝ × (S.punctured × ℝ) => G p.1 p.2)
    (h0 : ∀ z, G 0 z = z) (hm : ∀ s, IsMove α.toTangle (G s)) (hB : EndsOver S B α) :
    EndsOver S B (hm 1).tangle ∧ IsPinnedStep S B α (hm 1).tangle := by
  have hend : ∀ s (i : Fin α.numArcs) b,
      ((tangentMap thickeningModel thickeningModel (G s) (α.arc i (endTime b))).proj.1 :
        S.carrier) ∈ B := fun s i b =>
    (congrArg (fun z : FramedPoint S.punctured => (z.proj.1 : S.carrier) ∈ B)
      ((hm s).tangentMap_endPoint (i, b))).mpr (hB (i, b))
  exact ⟨fun p => hend 1 p.1 p.2, Equiv.refl _, fun _ => false, Equiv.refl _, fun _ => false,
    fun i p => tangentMap thickeningModel thickeningModel (G p.1) (α.loop i p.2),
    fun i p => tangentMap thickeningModel thickeningModel (G p.1) (α.arc i p.2),
    (contMDiff_moveFamily hG α.toTangle).1, (contMDiff_moveFamily hG α.toTangle).2,
    fun s => (hm s).isTangleBand, hend, fun i t => tangentMap_move_zero h0 _,
    fun i t _ => tangentMap_move_zero h0 _, fun i t => rfl, fun i t _ => rfl,
    fun i b => by cases b <;> rfl⟩

end Skein.MarkedBridge
