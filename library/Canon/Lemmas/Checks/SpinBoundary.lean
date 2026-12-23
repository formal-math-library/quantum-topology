/-
The spin structure that a spin manifold induces on its boundary.
-/
import Canon.Lemmas.Manifold.ChartPath
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Canon.Lemmas.Manifold.SpinTransport
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A spin structure restricts to the boundary

The sources say that a spin structure of a manifold `W` restricts to a spin structure of its
boundary.  The library states this as a relation, with a map from the frames of the boundary to the
frames of `W` among its arguments.  Here such a map is constructed for every oriented boundary, and
the spin structure of the boundary is shown to depend on that of `W` alone: the relation is the
graph of a map, the restriction.

## Main results

* `Checks.SpinBoundary.exists_outwardField`: a manifold with boundary has a vector field that points
  outward along the boundary.
* `Checks.SpinBoundary.frameMap`: the map of frame bundles that puts it in front of the frames.
* `Checks.SpinBoundary.existsUnique_isBoundaryOf`: every spin structure of `W` induces one and only
  one spin structure of the boundary.
-/

open Module Set
open scoped Manifold ContDiff Topology Bundle

noncomputable section

namespace Checks.SpinBoundary

open Manifold

section Field

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) 1 W]

/-- In every preferred chart around a boundary point the coordinate `0` of the point vanishes. -/
theorem extChartAt_apply_zero_of_mem {x z : W} (hx : z ∈ (extChartAt (𝓡∂ m) x).source)
    (hb : (𝓡∂ m).IsBoundaryPoint z) : (extChartAt (𝓡∂ m) x z) 0 = 0 := by
  rw [extChartAt_source] at hx
  refine le_antisymm (not_lt.1 fun hpos => ?_) (zero_le_extChartAt_apply_zero _ _)
  refine ((𝓡∂ m).isInteriorPoint_iff_not_isBoundaryPoint z).1 ?_ hb
  refine ((𝓡∂ m).isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas _ x) hx).2 ?_
  refine (chartAt (EuclideanHalfSpace m) x).mem_interior_extend_target
    ((chartAt (EuclideanHalfSpace m) x).map_source hx) ?_
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hpos

/-- A change between two charts of a manifold with boundary does not move a vector at a boundary
point from one side of the boundary to the other. -/
theorem tangentCoordChange_apply_zero_nonneg {x y z : W}
    (hx : z ∈ (extChartAt (𝓡∂ m) x).source) (hy : z ∈ (extChartAt (𝓡∂ m) y).source)
    (hb : (𝓡∂ m).IsBoundaryPoint z) {v : EuclideanSpace ℝ (Fin m)} (hv : 0 ≤ v 0) :
    0 ≤ (tangentCoordChange (𝓡∂ m) x y z v) 0 := by
  let ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin m)
  have hd := ℓ.hasFDerivAt.comp_hasFDerivWithinAt (extChartAt (𝓡∂ m) x z)
    (hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ m) ⟨hx, hy⟩)
  have hmin : IsLocalMinOn (ℓ ∘ (extChartAt (𝓡∂ m) y ∘ (extChartAt (𝓡∂ m) x).symm))
      (range (𝓡∂ m)) (extChartAt (𝓡∂ m) x z) := by
    refine Filter.Eventually.of_forall fun p => ?_
    show (extChartAt (𝓡∂ m) y ((extChartAt (𝓡∂ m) x).symm (extChartAt (𝓡∂ m) x z))) 0 ≤
      (extChartAt (𝓡∂ m) y ((extChartAt (𝓡∂ m) x).symm p)) 0
    rw [(extChartAt (𝓡∂ m) x).left_inv hx, extChartAt_apply_zero_of_mem hy hb]
    exact zero_le_extChartAt_apply_zero _ _
  refine hmin.hasFDerivWithinAt_nonneg hd (mem_posTangentConeAt_of_segment_subset ?_)
  rw [range_modelWithCornersEuclideanHalfSpace]
  refine (EuclideanHalfSpace.convex (n := m)).segment_subset
    (zero_le_extChartAt_apply_zero x z) ?_
  show 0 ≤ (extChartAt (𝓡∂ m) x z + v) 0
  rw [PiLp.add_apply]
  exact add_nonneg (zero_le_extChartAt_apply_zero x z) hv

/-- A change between two charts sends a vector that points outward at a boundary point to a
vector that points outward. -/
theorem tangentCoordChange_apply_zero_neg {x y z : W}
    (hx : z ∈ (extChartAt (𝓡∂ m) x).source) (hy : z ∈ (extChartAt (𝓡∂ m) y).source)
    (hb : (𝓡∂ m).IsBoundaryPoint z) {v : EuclideanSpace ℝ (Fin m)} (hv : v 0 < 0) :
    (tangentCoordChange (𝓡∂ m) x y z v) 0 < 0 := by
  by_contra h
  have h1 := tangentCoordChange_apply_zero_nonneg hy hx hb (not_lt.1 h)
  rw [tangentCoordChange_comp ⟨⟨hx, hy⟩, hx⟩, tangentCoordChange_self hx] at h1
  exact absurd hv (not_lt.2 h1)

end Field

section Field

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) ∞ W] [T2Space W]
  [SigmaCompactSpace W]

/-- A manifold with boundary has a continuous vector field that points outward along the whole
boundary. -/
theorem exists_outwardField :
    ∃ ν : ∀ w : W, TangentSpace (𝓡∂ m) w,
      Continuous (fun w => (⟨w, ν w⟩ : TangentBundle (𝓡∂ m) W)) ∧
        ∀ w, (𝓡∂ m).IsBoundaryPoint w → IsOutwardPointing (𝓡∂ m) w (ν w) := by
  have : IsManifold (𝓡∂ m) 1 W := .of_le (n := ∞) (by simp)
  let v₀ : EuclideanSpace ℝ (Fin m) := -EuclideanSpace.single (0 : Fin m) (1 : ℝ)
  have hv₀ : v₀ 0 < 0 := by simp [v₀]
  let ℓ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin m)).toLinearMap
  obtain ⟨ν, hν⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ m) (n := 0)
    (fun w : W => TangentSpace (𝓡∂ m) w)
    (fun w => {v | (𝓡∂ m).IsBoundaryPoint w → ℓ v < 0})
    (fun w => by
      by_cases hw : (𝓡∂ m).IsBoundaryPoint w
      · simp only [hw, forall_const]
        exact convex_halfSpace_lt ℓ.isLinear 0
      · simp only [hw, false_imp_iff]
        exact convex_univ) (fun x => by
      let e := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡∂ m) : W → Type _) x
      have hbase : e.baseSet = (chartAt (EuclideanHalfSpace m) x).source := rfl
      refine ⟨e.baseSet, e.open_baseSet.mem_nhds (mem_chart_source _ x),
        fun y => e.symmL ℝ y v₀, ?_, fun y hy hb => ?_⟩
      · refine e.contMDiffOn_section_baseSet_iff.2 ((contMDiffOn_const (c := v₀)).congr ?_)
        intro y hy
        rw [e.symmL_apply hy, e.apply_mk_symm hy]
      · have h1 := congrArg ℓ (DFunLike.congr_fun
          (TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡∂ m) hy) v₀)
        exact h1.trans_lt (tangentCoordChange_apply_zero_neg (by rwa [extChartAt_source])
          (mem_extChartAt_source y) hb hv₀))
  exact ⟨ν, ν.contMDiff.continuous, fun w hw =>
    (isOutwardPointing_iff_apply_zero_neg w (ν w)).2 ⟨hw, hν w hw⟩⟩

end Field

section Frames

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {j : M → W}

/-- An outward vector followed by the images of a basis of the tangent space of the boundary is a
basis of the tangent space of the manifold. -/
theorem exists_basis {x : M} (hj : MDifferentiableAt I (𝓡∂ m) j x) (hx : I.IsInteriorPoint x)
    (hinj : Function.Injective (mfderiv I (𝓡∂ m) j x))
    (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin m)))
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) {ν : TangentSpace (𝓡∂ m) (j x)}
    (hν : IsOutwardPointing (𝓡∂ m) (j x) ν) :
    ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡∂ m) (j x)),
      c (Fin.cast h 0) = ν ∧
        ∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I (𝓡∂ m) j x (b i) := by
  obtain ⟨hb, hneg⟩ := (isOutwardPointing_iff_apply_zero_neg _ _).1 hν
  let ℓ : TangentSpace (𝓡∂ m) (j x) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin m)).toLinearMap
  let v : Fin (finrank ℝ E + 1) → TangentSpace (𝓡∂ m) (j x) :=
    Fin.cons ν fun i => mfderiv I (𝓡∂ m) j x (b i)
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' _
      (LinearMap.ker_eq_bot.2 hinj), fun hmem => ?_⟩
    have hle : Submodule.span ℝ (range fun i => mfderiv I (𝓡∂ m) j x (b i)) ≤
        LinearMap.ker ℓ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact mfderiv_apply_zero_eq_zero hj hx hb (b i)
    exact hneg.ne (hle hmem)
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) := ⟨Fin.cast h 0⟩
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡∂ m) (j x)) :=
    basisOfLinearIndependentOfCardEqFinrank
      (hli.comp (Fin.cast h.symm) (Fin.cast_injective _)) (Fintype.card_fin _)
  have hc : ∀ k, c k = v (Fin.cast h.symm k) := fun k =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) k
  exact ⟨c, hc _, fun i => hc _⟩

variable [IsManifold I 1 M] {oM : Orientation I M} {ν : ∀ w : W, TangentSpace (𝓡∂ m) w}

/-- The frame `(ν, dj e_1, …, dj e_n)` of `W` at `j x` given by a frame `(e_1, …, e_n)` of `M` at
`x` and a vector field `ν` of `W`. -/
def frameVec (j : M → W) (ν : ∀ w : W, TangentSpace (𝓡∂ m) w)
    (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin m))) (p : OrientedFrameBundle oM)
    (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) : TangentBundle (𝓡∂ m) W :=
  Fin.cases (motive := fun _ => TangentBundle (𝓡∂ m) W) ⟨j p.1.1, ν (j p.1.1)⟩
    (fun i => tangentMap I (𝓡∂ m) j (p.1.2 i)) (Fin.cast h.symm k)

/-- The later vectors of the frame are the images of the vectors of the frame of the boundary. -/
theorem frameVec_succ (ν : ∀ w : W, TangentSpace (𝓡∂ m) w)
    (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin m))) (p : OrientedFrameBundle oM)
    (i : Fin (finrank ℝ E)) :
    frameVec j ν h p (Fin.cast h i.succ) =
      ⟨j p.1.1, mfderiv I (𝓡∂ m) j p.1.1 (OrientedFrameBundle.vec p i)⟩ := by
  obtain ⟨b, hb, hv⟩ := p.2
  change tangentMap I (𝓡∂ m) j (p.1.2 i) =
    ⟨j p.1.1, mfderiv I (𝓡∂ m) j p.1.1 (p.1.2 i).2⟩
  rw [hv i]
  rfl

variable [IsManifold (𝓡∂ m) 1 W] [BoundarylessManifold I M] {oW : Orientation (𝓡∂ m) W}

/-- The frames `(ν, dj e_1, …, dj e_n)`, with `ν` an outward vector field, are positively oriented
when `M` is the oriented boundary of `W`. -/
theorem isOrientedFrame_frameVec (hM : oM.IsBoundary j oW)
    (hν : ∀ w, (𝓡∂ m).IsBoundaryPoint w → IsOutwardPointing (𝓡∂ m) w (ν w))
    (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin m))) (p : OrientedFrameBundle oM) :
    IsOrientedFrame oW (j p.1.1, frameVec j ν h p) := by
  obtain ⟨hj, -, hrange, hinj, h', hor⟩ := hM
  have hbd : (𝓡∂ m).IsBoundaryPoint (j p.1.1) := by
    have hx : j p.1.1 ∈ (𝓡∂ m).boundary W := hrange ▸ mem_range_self _
    exact hx
  obtain ⟨b, hb, hv⟩ := p.2
  obtain ⟨c, hc0, hci⟩ := exists_basis ((hj p.1.1).mdifferentiableAt one_ne_zero)
    BoundarylessManifold.isInteriorPoint (hinj p.1.1) h b (hν _ hbd)
  refine ⟨c, (hor p.1.1 b c (by rw [hc0]; exact hν _ hbd) hci).1 hb, fun k => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = Fin.cast h l := ⟨Fin.cast h.symm k, by simp⟩
  refine Fin.cases ?_ (fun i => ?_) l
  · exact congrArg (fun v : TangentSpace (𝓡∂ m) (j p.1.1) =>
      (⟨j p.1.1, v⟩ : TangentBundle (𝓡∂ m) W)) hc0.symm
  · refine (frameVec_succ ν h p i).trans (congrArg (fun v : TangentSpace (𝓡∂ m) (j p.1.1) =>
      (⟨j p.1.1, v⟩ : TangentBundle (𝓡∂ m) W)) ?_)
    have hvec : OrientedFrameBundle.vec p i = b i := by
      change (p.1.2 i).2 = b i
      rw [hv i]
    rw [hvec]
    exact (hci i).symm

/-- The map of oriented frame bundles, from the boundary `M` of `W` to `W`, that puts an outward
vector field `ν` in front of the frames. -/
def frameMap (hM : oM.IsBoundary j oW)
    (hc : Continuous fun w => (⟨w, ν w⟩ : TangentBundle (𝓡∂ m) W))
    (hν : ∀ w, (𝓡∂ m).IsBoundaryPoint w → IsOutwardPointing (𝓡∂ m) w (ν w))
    (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin m))) :
    C(OrientedFrameBundle oM, OrientedFrameBundle oW) where
  toFun p := ⟨(j p.1.1, frameVec j ν h p), isOrientedFrame_frameVec hM hν h p⟩
  continuous_toFun := by
    have h1 : Continuous fun p : OrientedFrameBundle oM => j p.1.1 :=
      hM.1.continuous.comp (continuous_fst.comp continuous_subtype_val)
    refine Continuous.subtype_mk (h1.prodMk (continuous_pi fun k => ?_)) _
    obtain ⟨l, rfl⟩ : ∃ l, k = Fin.cast h l := ⟨Fin.cast h.symm k, by simp⟩
    refine Fin.cases ?_ (fun i => ?_) l
    · exact hc.comp h1
    · exact (ContMDiff.continuous_tangentMap hM.1 le_rfl).comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

/-- The map of frame bundles carries the turns of the plane of two vectors of a frame to the turns
of the plane of their images. -/
theorem frameMap_comp_rotationLoop (hM : oM.IsBoundary j oW)
    (hc : Continuous fun w => (⟨w, ν w⟩ : TangentBundle (𝓡∂ m) W))
    (hν : ∀ w, (𝓡∂ m).IsBoundaryPoint w → IsOutwardPointing (𝓡∂ m) w (ν w))
    (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin m))) (p : OrientedFrameBundle oM)
    (i k : Fin (finrank ℝ E)) (hik : i ≠ k) :
    (frameMap hM hc hν h).comp (OrientedFrameBundle.rotationLoop p i k hik) =
      OrientedFrameBundle.rotationLoop (frameMap hM hc hν h p) (Fin.cast h i.succ)
        (Fin.cast h k.succ) (fun e => hik (Fin.succ_injective _ (Fin.cast_injective h e))) := by
  have hvec : ∀ a : Fin (finrank ℝ E),
      OrientedFrameBundle.vec (frameMap hM hc hν h p) (Fin.cast h a.succ) =
        mfderiv I (𝓡∂ m) j p.1.1 (OrientedFrameBundle.vec p a) := fun a =>
    congrArg (fun q : TangentBundle (𝓡∂ m) W => (q.2 : EuclideanSpace ℝ (Fin m)))
      (frameVec_succ ν h p a)
  refine ContinuousMap.ext fun z => Subtype.ext (Prod.ext rfl (funext fun l => ?_))
  obtain ⟨l, rfl⟩ : ∃ a, l = Fin.cast h a := ⟨Fin.cast h.symm l, by simp⟩
  change frameVec j ν h (OrientedFrameBundle.rotationLoop p i k hik z) (Fin.cast h l) =
    ⟨j p.1.1, OrientedFrameBundle.rotatedVec (frameMap hM hc hν h p) (Fin.cast h i.succ)
      (Fin.cast h k.succ) z (Fin.cast h l)⟩
  refine Fin.cases ?_ (fun l => ?_) l
  · unfold OrientedFrameBundle.rotatedVec
    rw [if_neg (fun e => Fin.succ_ne_zero i (Fin.cast_injective h e).symm),
      if_neg (fun e => Fin.succ_ne_zero k (Fin.cast_injective h e).symm)]
    rfl
  · rw [frameVec_succ]
    change (⟨j p.1.1, mfderiv I (𝓡∂ m) j p.1.1
      (OrientedFrameBundle.rotatedVec p i k z l)⟩ : TangentBundle _ _) = _
    congr 1
    unfold OrientedFrameBundle.rotatedVec
    have hl : ∀ a : Fin (finrank ℝ E), Fin.cast h l.succ = Fin.cast h a.succ ↔ l = a := fun a => by
      rw [(Fin.cast_injective h).eq_iff, Fin.succ_inj]
    simp only [hl]
    split_ifs
    · rw [map_add, map_smul, map_smul, hvec, hvec]
      rfl
    · rw [map_add, map_smul, map_smul, hvec, hvec]
      rfl
    · rw [hvec]

end Frames

section Restriction

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) 1 W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {oM : Orientation I M} {oW : Orientation (𝓡∂ m) W} {j : M → W}

/-- A point of the oriented boundary carries a positive frame as soon as some positive frame of
the manifold there begins with an outward vector. -/
theorem exists_frame (hM : oM.IsBoundary j oW)
    (h : finrank ℝ E + 1 = finrank ℝ (EuclideanSpace ℝ (Fin m))) (x : M)
    (q : OrientedFrameBundle oW) (hq : q.1.1 = j x)
    (hout : IsOutwardPointing (𝓡∂ m) q.1.1 (OrientedFrameBundle.vec q (Fin.cast h 0))) :
    ∃ p : OrientedFrameBundle oM, p.1.1 = x := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hpos
  · obtain ⟨-, -, -, hinj, _, hor⟩ := hM
    have : IsNoetherian ℝ (TangentSpace (𝓡∂ m) (j x)) :=
      inferInstanceAs (IsNoetherian ℝ (EuclideanSpace ℝ (Fin m)))
    have : FiniteDimensional ℝ (TangentSpace I x) :=
      Module.Finite.of_injective (mfderiv I (𝓡∂ m) j x).toLinearMap (hinj x)
    have : IsEmpty (Fin (finrank ℝ E)) := h0 ▸ Fin.isEmpty
    let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ (TangentSpace I x)
    obtain ⟨⟨w, fr⟩, c, hc, hfr⟩ := q
    change w = j x at hq
    subst hq
    have hc0 : OrientedFrameBundle.vec (⟨(j x, fr), c, hc, hfr⟩ : OrientedFrameBundle oW)
        (Fin.cast h 0) = c (Fin.cast h 0) :=
      congrArg (fun v : TangentBundle (𝓡∂ m) W => (v.2 : EuclideanSpace ℝ (Fin m))) (hfr _)
    rw [hc0] at hout
    exact ⟨⟨(x, fun i => ⟨x, b i⟩), b, (hor x b c hout fun i => isEmptyElim i).2 hc,
      fun _ => rfl⟩, rfl⟩
  · exact OrientedFrameBundle.exists_proj_eq oM hpos x

variable [ConnectedSpace W] [ConnectedSpace M]

/-- Moving a spin structure along two paths one after the other is moving it along any path between
the first frame and the last. -/
theorem transport_transport {q₀ q₁ q₂ : OrientedFrameBundle oW} (τ : SpinStructureB oW q₀)
    (γ : Path q₀ q₁) (δ : Path q₁ q₂) (ε : Path q₀ q₂) :
    (τ.transport γ).transport δ = τ.transport ε := by
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_representsLoop_self g
  exact FundamentalGroup.RepresentsLoop.map_eq τ.1
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff γ.symm).2
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff δ.symm).2 hℓ))
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff ε.symm).2 hℓ)

/-- A spin structure of the boundary is determined by that of the manifold, whatever the map of
frame bundles and the path between the base frames. -/
theorem eq_of_isBoundaryOf {p₀ : OrientedFrameBundle oM} {q₀ : OrientedFrameBundle oW}
    {τ : SpinStructureB oW q₀} {σ σ' : SpinStructureB oM p₀}
    {F F' : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} {γ : Path q₀ (F p₀)}
    {γ' : Path q₀ (F' p₀)} (h : σ.IsBoundaryOf j F (τ.transport γ))
    (h' : σ'.IsBoundaryOf j F' (τ.transport γ')) : σ = σ' := by
  obtain ⟨-, -, -, ⟨hd, hF, -⟩, -⟩ := id h
  obtain ⟨-, -, -, ⟨hd', hF', -⟩, h5'⟩ := h'
  obtain ⟨K⟩ : F.Homotopic F' := by
    refine OrientedFrameBundle.homotopic_of_eq_off F F' (Fin.cast hd 0)
      (fun p => (hF p).1.trans (hF' p).1.symm) fun p i hi => ?_
    obtain ⟨i', rfl⟩ : ∃ i' : Fin (finrank ℝ E), i = Fin.cast hd i'.succ := by
      have h0 : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
      refine ⟨⟨(i : ℕ) - 1, by have := i.isLt; omega⟩, Fin.ext ?_⟩
      change (i : ℕ) = (i : ℕ) - 1 + 1
      omega
    rw [(hF p).2.2 i', (hF' p).2.2 i']
  have h2 := h.of_homotopy K hd' hF'
  rw [transport_transport τ γ (K.evalAt p₀) γ'] at h2
  obtain ⟨-, -, -, -, h5⟩ := h2
  exact Subtype.ext (MonoidHom.ext fun g => (h5 g).trans (h5' g).symm)

/-- **A spin structure restricts to the boundary.**  Let the connected manifold `M` be the oriented
boundary of the connected manifold `W`.  Every spin structure of `W` induces one and only one spin
structure of `M`. -/
theorem existsUnique_isBoundaryOf [IsManifold (𝓡∂ m) ∞ W] [T2Space W] [SigmaCompactSpace W]
    [BoundarylessManifold I M] (hM : oM.IsBoundary j oW) (p₀ : OrientedFrameBundle oM)
    {q₀ : OrientedFrameBundle oW} (τ : SpinStructureB oW q₀) :
    ∃! σ : SpinStructureB oM p₀,
      ∃ (F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)) (γ : Path q₀ (F p₀)),
        σ.IsBoundaryOf j F (τ.transport γ) := by
  obtain ⟨ν, hc, hν⟩ := exists_outwardField (m := m) (W := W)
  obtain ⟨hj, hemb, hrange, -, h, -⟩ := id hM
  let F := frameMap hM hc hν h
  obtain ⟨γ⟩ := OrientedFrameBundle.joined q₀ (F p₀)
  have hξ : IsSpinClass ((τ.transport γ).1.comp (FundamentalGroup.map F p₀)) :=
    fun p i k hik g hg => by
      have h1 := hg.map F
      rw [frameMap_comp_rotationLoop] at h1
      exact (τ.transport γ).2 _ _ _ _ _ h1
  have hbd : SpinStructureB.IsBoundaryOf ⟨_, hξ⟩ j F (τ.transport γ) := by
    refine ⟨hj, hemb, hrange, ⟨h, fun p => ⟨rfl, hν _ ?_, frameVec_succ ν h p⟩,
      exists_frame hM h⟩, fun _ => rfl⟩
    have hx : j p.1.1 ∈ (𝓡∂ m).boundary W := hrange ▸ mem_range_self _
    exact hx
  exact ⟨_, ⟨F, γ, hbd⟩, fun σ' ⟨F', γ', h'⟩ => eq_of_isBoundaryOf h' hbd⟩

end Restriction

end Checks.SpinBoundary
