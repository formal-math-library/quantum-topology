/-
Spin linked bordisms with the marks changed on parts of the ends.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Flip

/-!
# Marks on the parts of the ends

A locally constant sign on the surface of an end changes the marks over the frames of that end
and so no restriction and no twisting.  On the middle surface of a composite the change moves
from one factor to the other.  The flips are the changes by the constant `-1`.

## Main definitions

* `Canon.SpinLinkedBordism.markIn`, `markOut`: the changes at the two ends.

## Main results

* `Canon.SpinLinkedBordism.markOut_comp`: a change moves across the middle surface.
* `Canon.SpinLinkedBordism.markIn_comp`, `markIn_sum`, `markIn_const`, `IsEquivalent.markIn`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace PathTransport

/-- Marks that are constant along every path fix every transport. -/
theorem gauge_eq_self_of_isLocallyConstant {X G : Type*} [TopologicalSpace X] [CommGroup G]
    (τ : PathTransport X G) {h : X → G} (hh : IsLocallyConstant h) : τ.gauge h = τ :=
  ext' fun {a b} γ => by
    have := (hh.comp_continuous γ.continuous).apply_eq_of_isPreconnected
      isPreconnected_univ (mem_univ (0 : unitInterval)) (mem_univ 1)
    simp only [comp_apply, Path.source, Path.target] at this
    rw [gauge_toFun, this, mul_comm _ (τ.toFun γ), mul_assoc, inv_mul_cancel, mul_one]

end PathTransport

namespace Canon

namespace LinkedBordism

variable {S T : BordismB.ExtendedSurface} (M : LinkedBordism S.toOther T.toOther)

/-- The marks `u` over the points of the incoming end, `1` elsewhere. -/
def inMark (u : S.surface.carrier → ℤˣ)
    (p : _root_.Manifold.OrientedFrameBundle M.freeOrientation) : ℤˣ :=
  extend (fun x => M.bordism.inCollar (x, 0)) u (fun _ => 1)
    ((proj p : M.linkFree) : M.bordism.carrier)

/-- The marks `u` over the points of the outgoing end, `1` elsewhere. -/
def outMark (u : T.surface.carrier → ℤˣ)
    (p : _root_.Manifold.OrientedFrameBundle M.freeOrientation) : ℤˣ :=
  extend (fun x => M.bordism.outCollar (x, 0)) u (fun _ => 1)
    ((proj p : M.linkFree) : M.bordism.carrier)

theorem inMark_of_notMem (u : S.surface.carrier → ℤˣ)
    {p : _root_.Manifold.OrientedFrameBundle M.freeOrientation}
    (h : ∀ x, M.bordism.inCollar (x, 0) ≠ ((proj p : M.linkFree) : M.bordism.carrier)) :
    M.inMark u p = 1 :=
  extend_apply' _ _ _ fun ⟨x, hx⟩ => h x hx

theorem inMark_inFreeFrame (u : S.surface.carrier → ℤˣ)
    (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    M.inMark u (M.inFreeFrame p) = u p.1.1 := by
  rw [inMark, proj_inFreeFrame]
  exact (show Injective fun x => M.bordism.inCollar (x, (0 : EuclideanHalfSpace 1)) from
    fun a b h => (Prod.ext_iff.1 (M.bordism.isOpenEmbedding_inCollar.injective h)).1).extend_apply
    _ _ _

theorem inMark_outFreeFrame (u : S.surface.carrier → ℤˣ)
    (p : _root_.Manifold.OrientedFrameBundle T.surface.orientation) :
    M.inMark u (M.outFreeFrame p) = 1 := by
  rw [inMark, proj_outFreeFrame, extend_apply']
  rintro ⟨x, hx⟩
  exact disjoint_left.1 M.bordism.disjoint_collars ⟨(x, 0), hx⟩ ⟨(p.1.1, 0), rfl⟩

theorem outMark_outFreeFrame (u : T.surface.carrier → ℤˣ)
    (p : _root_.Manifold.OrientedFrameBundle T.surface.orientation) :
    M.outMark u (M.outFreeFrame p) = u p.1.1 := by
  rw [outMark, proj_outFreeFrame]
  exact (show Injective fun x => M.bordism.outCollar (x, (0 : EuclideanHalfSpace 1)) from
    fun a b h => (Prod.ext_iff.1 (M.bordism.isOpenEmbedding_outCollar.injective h)).1).extend_apply
    _ _ _

theorem outMark_inFreeFrame (u : T.surface.carrier → ℤˣ)
    (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    M.outMark u (M.inFreeFrame p) = 1 := by
  rw [outMark, proj_inFreeFrame, extend_apply']
  rintro ⟨x, hx⟩
  exact disjoint_left.1 M.bordism.disjoint_collars ⟨(p.1.1, 0), rfl⟩ ⟨(x, 0), hx⟩

end LinkedBordism

namespace SpinLinkedBordism

open _root_.Manifold (RigidSpinStructure)
open _root_.Manifold.RigidSpinStructure (gauge_gauge gauge_one isPullback_id isPullback_id_iff)

variable {S T U : BordismB.ExtendedSpinSurface}

/-- Changes of marks that agree over the frames of the ends give isomorphic structures. -/
theorem isPullback_id_gauge_of_eqOn (M : SpinLinkedBordism S T)
    {g g' : _root_.Manifold.OrientedFrameBundle M.freeOrientation → ℤˣ}
    (h : EqOn g g' M.freeEndFrames) :
    (M.spin.gauge g).IsPullback id (M.spin.gauge g') M.freeEndFrames :=
  isPullback_id_iff.2 ⟨fun p => g' p * g p,
    fun p hp => show g' p * g p = 1 by rw [h hp, Int.units_mul_self],
    by simp only [gauge_gauge, ← mul_assoc, Int.units_mul_self, one_mul]⟩

/-- The marks changed by `u` over the incoming end. -/
def markIn (M : SpinLinkedBordism S T) {u : S.toExtendedSurface.surface.carrier → ℤˣ}
    (hu : IsLocallyConstant u) : SpinLinkedBordism S T where
  toLinkedBordism := M.toLinkedBordism
  spin := M.spin.gauge (M.toLinkedBordism.inMark u)
  restricts_in := by
    rw [RigidSpinStructure.transport_gauge, PathTransport.comap_gauge, M.restricts_in]
    refine PathTransport.gauge_eq_self_of_isLocallyConstant _ ?_
    rw [show M.toLinkedBordism.inMark u ∘ M.inFreeFrame = u ∘ fun p => p.1.1 from
      funext fun p => M.toLinkedBordism.inMark_inFreeFrame u p]
    exact hu.comp_continuous (continuous_fst.comp continuous_subtype_val)
  restricts_out := by
    rw [RigidSpinStructure.transport_gauge, PathTransport.comap_gauge, M.restricts_out]
    refine PathTransport.gauge_eq_self_of_isLocallyConstant _ ?_
    rw [show M.toLinkedBordism.inMark u ∘ M.outFreeFrame = fun _ => 1 from
      funext fun p => M.toLinkedBordism.inMark_outFreeFrame u p]
    exact IsLocallyConstant.const _
  twisted x hx := (M.twisted x hx).gauge _

/-- The marks changed by `u` over the outgoing end. -/
def markOut (M : SpinLinkedBordism S T) {u : T.toExtendedSurface.surface.carrier → ℤˣ}
    (hu : IsLocallyConstant u) : SpinLinkedBordism S T where
  toLinkedBordism := M.toLinkedBordism
  spin := M.spin.gauge (M.toLinkedBordism.outMark u)
  restricts_in := by
    rw [RigidSpinStructure.transport_gauge, PathTransport.comap_gauge, M.restricts_in]
    refine PathTransport.gauge_eq_self_of_isLocallyConstant _ ?_
    rw [show M.toLinkedBordism.outMark u ∘ M.inFreeFrame = fun _ => 1 from
      funext fun p => M.toLinkedBordism.outMark_inFreeFrame u p]
    exact IsLocallyConstant.const _
  restricts_out := by
    rw [RigidSpinStructure.transport_gauge, PathTransport.comap_gauge, M.restricts_out]
    refine PathTransport.gauge_eq_self_of_isLocallyConstant _ ?_
    rw [show M.toLinkedBordism.outMark u ∘ M.outFreeFrame = u ∘ fun p => p.1.1 from
      funext fun p => M.toLinkedBordism.outMark_outFreeFrame u p]
    exact hu.comp_continuous (continuous_fst.comp continuous_subtype_val)
  twisted x hx := (M.twisted x hx).gauge _

/-- A change of the marks over the incoming end is an involution. -/
theorem markIn_markIn (M : SpinLinkedBordism S T)
    {u : S.toExtendedSurface.surface.carrier → ℤˣ} (hu : IsLocallyConstant u) :
    ((M.markIn hu).markIn hu).IsEquivalent M :=
  isEquivalent_of_isPullback_id M <| by
    show ((M.spin.gauge _).gauge _).IsPullback id M.spin M.freeEndFrames
    exact isPullback_id_iff.2 ⟨fun _ => 1, fun _ _ => rfl, (gauge_gauge _ _ _).trans
      (congrArg M.spin.gauge (funext fun _ => Int.units_mul_self _))⟩

/-- **Changes of marks respect equivalence.** -/
theorem IsEquivalent.markIn {M N : SpinLinkedBordism S T} (h : M.IsEquivalent N)
    {u : S.toExtendedSurface.surface.carrier → ℤˣ} (hu : IsLocallyConstant u) :
    (M.markIn hu).IsEquivalent (N.markIn hu) := by
  obtain ⟨hw, φ, hK, hφ, hin, hout, hl, hq⟩ := h
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 φ := φ.contMDiff.of_le (by simp)
  refine ⟨hw, φ, hK, hφ, hin, hout, hl, hq.gauge_both
    (_root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x)
    (_root_.Manifold.contMDiff_opensMap hc hK) 1 ?_⟩
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · rw [push_inFreeFrame hφ hc hK hin p, LinkedBordism.inMark_inFreeFrame,
      LinkedBordism.inMark_inFreeFrame, mul_one]
  · rw [push_outFreeFrame hφ hc hK hout p, LinkedBordism.inMark_outFreeFrame,
      LinkedBordism.inMark_outFreeFrame, mul_one]

/-- A constant change at the incoming end is a flip. -/
theorem markIn_const (M : SpinLinkedBordism S T) (a : ℤˣ) :
    (M.markIn (IsLocallyConstant.const a)).IsEquivalent (M.flipEnds a 1) :=
  isEquivalent_of_isPullback_id (M.flipEnds a 1) <| isPullback_id_gauge_of_eqOn M <| by
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩) <;>
      simp [LinkedBordism.inMark_inFreeFrame, LinkedBordism.inMark_outFreeFrame]

/-- **A change of marks moves across the middle surface.** -/
theorem markOut_comp_markIn (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U)
    {u : T.toExtendedSurface.surface.carrier → ℤˣ} (hu : IsLocallyConstant u) :
    ((M.markOut hu).comp (N.markIn hu)).IsEquivalent (M.comp N) := by
  let G := M.bordism.gluing N.bordism
  let g : _root_.Manifold.OrientedFrameBundle
      (M.toLinkedBordism.comp N.toLinkedBordism).freeOrientation → ℤˣ := fun p =>
    extend (fun x => G.inl (M.bordism.outCollar (x, 0))) u (fun _ => 1)
      (Subtype.val (proj (o := (M.toLinkedBordism.comp N.toLinkedBordism).freeOrientation) p))
  have hinj : Injective fun x => G.inl (M.bordism.outCollar (x, (0 : EuclideanHalfSpace 1))) :=
    fun a b h => (Prod.ext_iff.1
      (M.bordism.isOpenEmbedding_outCollar.injective (G.inl_injective h))).1
  have hl : ∀ p a, ((proj (o := M.freeOrientation) p : M.linkFree) : M.bordism.carrier) = a →
      g (M.pushInl N.toLinkedBordism p) =
        extend (fun x => G.inl (M.bordism.outCollar (x, 0))) u (fun _ => 1) (G.inl a) := by
    rintro p _ rfl
    rfl
  have hr : ∀ p b, ((proj (o := N.freeOrientation) p : N.linkFree) : N.bordism.carrier) = b →
      g (M.pushInr N.toLinkedBordism p) =
        extend (fun x => G.inl (M.bordism.outCollar (x, 0))) u (fun _ => 1) (G.inr b) := by
    rintro p _ rfl
    rfl
  have hli : ∀ p, g (M.pushInl N.toLinkedBordism (M.inFreeFrame p)) = 1 := fun p => by
    rw [hl _ _ (M.toLinkedBordism.proj_inFreeFrame p), extend_apply']
    rintro ⟨x, hx⟩
    exact disjoint_left.1 M.bordism.disjoint_collars ⟨(p.1.1, 0), rfl⟩
      ⟨(x, 0), G.inl_injective hx⟩
  have hlo : ∀ p, g (M.pushInl N.toLinkedBordism (M.outFreeFrame p)) = u p.1.1 := fun p => by
    rw [hl _ _ (M.toLinkedBordism.proj_outFreeFrame p)]
    exact hinj.extend_apply _ _ _
  have hro : ∀ p, g (M.pushInr N.toLinkedBordism (N.outFreeFrame p)) = 1 := fun p => by
    rw [hr _ _ (N.toLinkedBordism.proj_outFreeFrame p), extend_apply']
    rintro ⟨x, hx⟩
    obtain ⟨y, -, hy⟩ := G.inl_eq_inr_iff.1 hx
    exact disjoint_left.1 N.bordism.disjoint_collars ⟨(y, 0), rfl⟩ ⟨(p.1.1, 0), hy⟩
  refine isEquivalent_of_isPullback_id (M.comp N)
    (_root_.Manifold.RigidSpinStructure.isPullback_id_trans
      (IsSpinComp.isPullback_id (M := M.markOut hu) (N := N.markIn hu)
        (q := (M.comp N).spin.gauge g) ⟨?_, ?_⟩ (isSpinComp_comp _ _)) ?_)
  · refine (isSpinComp_comp M N).1.gauge_both (M.preserves_inlFree _) (M.contMDiff_inlFree _) 1 ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · show M.toLinkedBordism.outMark u (M.inFreeFrame p) = _
      rw [LinkedBordism.outMark_inFreeFrame, mul_one]
      exact (hli p).symm
    · show M.toLinkedBordism.outMark u (M.outFreeFrame p) = _
      rw [LinkedBordism.outMark_outFreeFrame, mul_one]
      exact (hlo p).symm
  · refine (isSpinComp_comp M N).2.gauge_both (M.preserves_inrFree _) (M.contMDiff_inrFree _) 1 ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · show N.toLinkedBordism.inMark u (N.inFreeFrame p) = _
      rw [LinkedBordism.inMark_inFreeFrame, mul_one]
      exact ((hlo p).symm.trans (congrArg g (M.pushInl_outFreeFrame N.toLinkedBordism p)))
    · show N.toLinkedBordism.inMark u (N.outFreeFrame p) = _
      rw [LinkedBordism.inMark_outFreeFrame, mul_one]
      exact (hro p).symm
  · refine isPullback_id_iff.2 ⟨g, fun p hp => ?_, rfl⟩
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (congrArg g (M.toLinkedBordism.pushInl_inFreeFrame N.toLinkedBordism a)).symm.trans
        (hli a)
    · exact (congrArg g (M.toLinkedBordism.pushInr_outFreeFrame N.toLinkedBordism a)).symm.trans
        (hro a)

/-- A change of marks at the outgoing end acts as the change at the incoming one of the next. -/
theorem markOut_comp (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U)
    {u : T.toExtendedSurface.surface.carrier → ℤˣ} (hu : IsLocallyConstant u) :
    ((M.markOut hu).comp N).IsEquivalent (M.comp (N.markIn hu)) :=
  ((IsEquivalent.refl _).comp (N.markIn_markIn hu).symm).trans
    (markOut_comp_markIn M (N.markIn hu) hu)

/-- **A change of marks before a composite is one of the composite.** -/
theorem markIn_comp (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U)
    {u : S.toExtendedSurface.surface.carrier → ℤˣ} (hu : IsLocallyConstant u) :
    ((M.markIn hu).comp N).IsEquivalent ((M.comp N).markIn hu) := by
  let G := M.bordism.gluing N.bordism
  let g := (M.toLinkedBordism.comp N.toLinkedBordism).inMark u
  refine isEquivalent_of_isPullback_id ((M.comp N).markIn hu)
    (IsSpinComp.isPullback_id (M := M.markIn hu) (N := N) (q := (M.comp N).spin.gauge g) ⟨?_, ?_⟩
      (isSpinComp_comp _ _))
  · refine (isSpinComp_comp M N).1.gauge_both (M.preserves_inlFree _) (M.contMDiff_inlFree _) 1 ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · show M.toLinkedBordism.inMark u (M.inFreeFrame p) = g (M.pushInl _ (M.inFreeFrame p)) * 1
      rw [LinkedBordism.inMark_inFreeFrame, mul_one, M.toLinkedBordism.pushInl_inFreeFrame]
      exact (LinkedBordism.inMark_inFreeFrame _ u p).symm
    · show M.toLinkedBordism.inMark u (M.outFreeFrame p) = g (M.pushInl _ (M.outFreeFrame p)) * 1
      rw [LinkedBordism.inMark_outFreeFrame, mul_one]
      refine (LinkedBordism.inMark_of_notMem _ u fun x hx => ?_).symm
      exact disjoint_left.1 M.bordism.disjoint_collars ⟨(x, 0), rfl⟩ ⟨(p.1.1, 0),
        ((G.inl_injective hx).trans (M.toLinkedBordism.proj_outFreeFrame p)).symm⟩
  · refine ((N.spin.gauge_one).symm ▸ ((isSpinComp_comp M N).2.gauge_both (g := fun _ => 1)
      (g' := g) (M.preserves_inrFree _) (M.contMDiff_inrFree _) 1 fun q _ => ?_))
    rw [mul_one]
    refine (LinkedBordism.inMark_of_notMem _ u fun x hx => ?_).symm
    obtain ⟨y, hy, -⟩ := G.inl_eq_inr_iff.1 hx
    exact disjoint_left.1 M.bordism.disjoint_collars ⟨(x, 0), rfl⟩ ⟨(y, 0), hy.symm⟩

/-- **Changes of marks of a disjoint union.** -/
theorem markIn_sum {S' T' : BordismB.ExtendedSpinSurface} (M : SpinLinkedBordism S T)
    (N : SpinLinkedBordism S' T') {u : S.toExtendedSurface.surface.carrier → ℤˣ}
    {v : S'.toExtendedSurface.surface.carrier → ℤˣ} (hu : IsLocallyConstant u)
    (hv : IsLocallyConstant v)
    {w : (S.disjointUnion S').toExtendedSurface.surface.carrier → ℤˣ} (hw : IsLocallyConstant w)
    (hl : ∀ a, w (Sum.inl a) = u a) (hr : ∀ b, w (Sum.inr b) = v b) :
    ((M.markIn hu).sum (N.markIn hv)).IsEquivalent ((M.sum N).markIn hw) := by
  refine isEquivalent_of_isPullback_id ((M.sum N).markIn hw)
    (isPullback_id_sum (comap_sum_inl _ _) (comap_sum_inr _ _) ?_ ?_)
  · refine ((comap_sum_inl M N ▸
      _root_.Manifold.RigidSpinStructure.isPullback_comap _ _ _).mono (subset_univ _)).gauge_both
        (M.preserves_sumInlFree _) (M.contMDiff_sumInlFree _) 1 ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · show M.toLinkedBordism.inMark u (M.inFreeFrame p) =
        (M.toLinkedBordism.sumOver N.toLinkedBordism).inMark w
          (push (M.preserves_sumInlFree _) (M.contMDiff_sumInlFree _) (M.inFreeFrame p)) * 1
      rw [M.toLinkedBordism.push_sumInlFree_inFreeFrame N.toLinkedBordism p,
        LinkedBordism.inMark_inFreeFrame, mul_one]
      exact ((LinkedBordism.inMark_inFreeFrame _ w _).trans (hl _)).symm
    · show M.toLinkedBordism.inMark u (M.outFreeFrame p) =
        (M.toLinkedBordism.sumOver N.toLinkedBordism).inMark w
          (push (M.preserves_sumInlFree _) (M.contMDiff_sumInlFree _) (M.outFreeFrame p)) * 1
      rw [M.toLinkedBordism.push_sumInlFree_outFreeFrame N.toLinkedBordism p,
        LinkedBordism.inMark_outFreeFrame, mul_one]
      exact (LinkedBordism.inMark_outFreeFrame _ w _).symm
  · refine ((comap_sum_inr M N ▸
      _root_.Manifold.RigidSpinStructure.isPullback_comap _ _ _).mono (subset_univ _)).gauge_both
        (M.preserves_sumInrFree _) (M.contMDiff_sumInrFree _) 1 ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · show N.toLinkedBordism.inMark v (N.inFreeFrame p) =
        (M.toLinkedBordism.sumOver N.toLinkedBordism).inMark w
          (push (M.preserves_sumInrFree _) (M.contMDiff_sumInrFree _) (N.inFreeFrame p)) * 1
      rw [M.toLinkedBordism.push_sumInrFree_inFreeFrame N.toLinkedBordism p,
        LinkedBordism.inMark_inFreeFrame, mul_one]
      exact ((LinkedBordism.inMark_inFreeFrame _ w _).trans (hr _)).symm
    · show N.toLinkedBordism.inMark v (N.outFreeFrame p) =
        (M.toLinkedBordism.sumOver N.toLinkedBordism).inMark w
          (push (M.preserves_sumInrFree _) (M.contMDiff_sumInrFree _) (N.outFreeFrame p)) * 1
      rw [M.toLinkedBordism.push_sumInrFree_outFreeFrame N.toLinkedBordism p,
        LinkedBordism.inMark_outFreeFrame, mul_one]
      exact (LinkedBordism.inMark_outFreeFrame _ w _).symm

end SpinLinkedBordism

end Canon

end
