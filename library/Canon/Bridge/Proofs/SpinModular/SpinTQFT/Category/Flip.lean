/-
Flips of spin linked bordisms.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Congr
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Sum
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.TwistedComap

/-!
# Flips of spin linked bordisms

Changing the marks by constants `a` and `b` over the frames of the two ends changes no
restriction and no twisting.  Up to equivalence only the quotient of the two constants matters,
since a constant change of all marks changes nothing.  The flips are the changes by `-1` at one
end: they are involutions up to equivalence, equivalent to one another, and they commute with
composition and disjoint union.

## Main definitions

* `Canon.SpinLinkedBordism.flipEnds M a b`, `flipIn`, `flipOut`.

## Main results

* `Canon.SpinLinkedBordism.IsEquivalent.flipEnds`: flips respect equivalence.
* `Canon.SpinLinkedBordism.flipIn_flipIn`, `flipIn_flipOut`.
* `Canon.SpinLinkedBordism.flipIn_comp`, `comp_flipOut`, `flipIn_sum`.
* `Canon.SpinLinkedBordism.flipIn_of_isEmpty`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace PathTransport

variable {X G : Type*} [TopologicalSpace X] [CommGroup G]

/-- Changes of marks that differ by a constant agree. -/
theorem gauge_mul_const (τ : PathTransport X G) (h : X → G) (c : G) :
    τ.gauge (fun p => h p * c) = τ.gauge h :=
  ext' fun {a b} γ => by
    simp only [gauge_toFun, mul_inv_rev, mul_comm (h b) c, mul_assoc]
    rw [mul_left_comm (τ.toFun γ) c, mul_left_comm (h a)⁻¹ c, inv_mul_cancel_left]

end PathTransport

namespace Manifold.RigidSpinStructure

open OrientedFrameBundle

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {o : Orientation I M} {o' : Orientation I M'}

/-- Changes of marks upstairs and downstairs that agree on the prescribed frames up to one
constant keep a pull-back. -/
theorem IsPullback.gauge_both {f : M → M'} (hf : o.Preserves o' f) (hc : ContMDiff I I 1 f)
    {q : RigidSpinStructure o} {q' : RigidSpinStructure o'} {A : Set (OrientedFrameBundle o)}
    (h : q.IsPullback f q' A) {g : OrientedFrameBundle o → ℤˣ}
    {g' : OrientedFrameBundle o' → ℤˣ} (c : ℤˣ) (hg : ∀ p ∈ A, g p = g' (push hf hc p) * c) :
    (q.gauge g).IsPullback f (q'.gauge g') A := by
  obtain ⟨k, hk, e⟩ := (isPullback_iff hf hc).1 h
  refine (isPullback_iff hf hc).2
    ⟨fun p => g' (push hf hc p) * k p * g p * c, fun p hp => ?_, ?_⟩
  · simp only [hk p hp, hg p hp, mul_one]
    rw [← mul_assoc, Int.units_mul_self, one_mul, Int.units_mul_self]
  · rw [transport_gauge, e, transport_gauge, PathTransport.comap_gauge,
      PathTransport.gauge_gauge, PathTransport.gauge_gauge]
    refine (PathTransport.gauge_mul_const _ (fun p => k p * g p) c).symm.trans
      (congrArg _ (funext fun p => ?_))
    simp only [comp_apply, ← mul_assoc, Int.units_mul_self, one_mul]

end Manifold.RigidSpinStructure

namespace Canon

namespace LinkedBordism

variable {S T : BordismB.ExtendedSurface} (M : LinkedBordism S.toOther T.toOther)

/-- The frames of the two ends are different. -/
theorem inFreeFrame_ne_outFreeFrame (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation)
    (p' : _root_.Manifold.OrientedFrameBundle T.surface.orientation) :
    M.inFreeFrame p ≠ M.outFreeFrame p' := fun e =>
  disjoint_left.1 M.bordism.disjoint_collars ⟨(p.1.1, 0), rfl⟩ ⟨(p'.1.1, 0),
    ((M.proj_inFreeFrame p).symm.trans (by rw [e]; exact M.proj_outFreeFrame p')).symm⟩

/-- The marks `a` over the frames of the incoming end, `b` over those of the outgoing end and `1`
elsewhere. -/
def endMarks (a b : ℤˣ) (p : _root_.Manifold.OrientedFrameBundle M.freeOrientation) : ℤˣ :=
  (range M.inFreeFrame).mulIndicator (fun _ => a) p *
    (range M.outFreeFrame).mulIndicator (fun _ => b) p

@[simp]
theorem endMarks_inFreeFrame (a b : ℤˣ)
    (p : _root_.Manifold.OrientedFrameBundle S.surface.orientation) :
    M.endMarks a b (M.inFreeFrame p) = a := by
  rw [endMarks, mulIndicator_of_mem (mem_range_self p), mulIndicator_of_notMem, mul_one]
  rintro ⟨p', h⟩
  exact M.inFreeFrame_ne_outFreeFrame p p' h.symm

@[simp]
theorem endMarks_outFreeFrame (a b : ℤˣ)
    (p : _root_.Manifold.OrientedFrameBundle T.surface.orientation) :
    M.endMarks a b (M.outFreeFrame p) = b := by
  rw [endMarks, mulIndicator_of_mem (mem_range_self p), mulIndicator_of_notMem, one_mul]
  rintro ⟨p', h⟩
  exact M.inFreeFrame_ne_outFreeFrame p' p h

theorem endMarks_one_one : M.endMarks 1 1 = fun _ => 1 := by
  funext p
  simp [endMarks]

theorem endMarks_of_notMem (a b : ℤˣ) {p : _root_.Manifold.OrientedFrameBundle M.freeOrientation}
    (hp : p ∉ M.freeEndFrames) : M.endMarks a b p = 1 := by
  rw [endMarks, mulIndicator_of_notMem fun h => hp (Or.inl h),
    mulIndicator_of_notMem fun h => hp (Or.inr h), one_mul]

/-- Marks that differ by a constant at both ends give isomorphic structures. -/
theorem isPullback_id_gauge_endMarks (q : _root_.Manifold.RigidSpinStructure M.freeOrientation)
    {a b a' b' : ℤˣ} (c : ℤˣ) (ha : a = a' * c) (hb : b = b' * c) :
    (q.gauge (M.endMarks a b)).IsPullback id (q.gauge (M.endMarks a' b')) M.freeEndFrames := by
  refine (_root_.Manifold.RigidSpinStructure.isPullback_id q _).gauge_both
    (_root_.Manifold.Orientation.Preserves.id _) contMDiff_id c ?_
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · rw [_root_.Manifold.OrientedFrameBundle.push_id, endMarks_inFreeFrame, endMarks_inFreeFrame,
      ha]
  · rw [_root_.Manifold.OrientedFrameBundle.push_id, endMarks_outFreeFrame, endMarks_outFreeFrame,
      hb]

variable {U : BordismB.ExtendedSurface} (N : LinkedBordism T.toOther U.toOther)

/-- The seam frames of a composite are no end frames. -/
theorem pushInl_outFreeFrame_notMem
    (p : _root_.Manifold.OrientedFrameBundle T.surface.orientation) :
    M.pushInl N (M.outFreeFrame p) ∉ (M.comp N).freeEndFrames := by
  rintro (⟨p', h⟩ | ⟨p', h⟩)
  · rw [← M.pushInl_inFreeFrame N p'] at h
    have h' := congrArg (fun z => ((proj (o := (M.comp N).freeOrientation) z :
      (M.comp N).linkFree) : (M.comp N).bordism.carrier)) h
    exact disjoint_left.1 M.bordism.disjoint_collars ⟨(p'.1.1, 0), rfl⟩ ⟨(p.1.1, 0),
      ((M.proj_inFreeFrame p').symm.trans
        (((M.bordism.gluing N.bordism).inl_injective h').trans (M.proj_outFreeFrame p))).symm⟩
  · rw [← M.pushInr_outFreeFrame N p'] at h
    have h' := congrArg (fun z => ((proj (o := (M.comp N).freeOrientation) z :
      (M.comp N).linkFree) : (M.comp N).bordism.carrier)) h.symm
    have h'' : (M.bordism.gluing N.bordism).inl (M.bordism.outCollar (p.1.1, 0)) =
        (M.bordism.gluing N.bordism).inr (N.bordism.outCollar (p'.1.1, 0)) :=
      ((congrArg _ (M.proj_outFreeFrame p)).symm.trans h').trans
        (congrArg _ (N.proj_outFreeFrame p'))
    obtain ⟨y, -, hy⟩ := (M.bordism.gluing N.bordism).inl_eq_inr_iff.1 h''
    exact disjoint_left.1 N.bordism.disjoint_collars ⟨(y, 0), rfl⟩ ⟨_, hy⟩

end LinkedBordism

namespace SpinLinkedBordism

open _root_.Manifold (RigidSpinStructure)
open _root_.Manifold.RigidSpinStructure (gauge_gauge gauge_one isPullback_id isPullback_id_iff)

variable {S T U : BordismB.ExtendedSpinSurface}

/-- The marks changed by `a` over the frames of the incoming end and by `b` over those of the
outgoing one. -/
def flipEnds (M : SpinLinkedBordism S T) (a b : ℤˣ) : SpinLinkedBordism S T where
  toLinkedBordism := M.toLinkedBordism
  spin := M.spin.gauge (M.toLinkedBordism.endMarks a b)
  restricts_in := by
    rw [RigidSpinStructure.transport_gauge, PathTransport.comap_gauge,
      show M.toLinkedBordism.endMarks a b ∘ M.inFreeFrame = fun _ => 1 * a from
        funext fun p => by simp, PathTransport.gauge_mul_const, PathTransport.gauge_one,
      M.restricts_in]
  restricts_out := by
    rw [RigidSpinStructure.transport_gauge, PathTransport.comap_gauge,
      show M.toLinkedBordism.endMarks a b ∘ M.outFreeFrame = fun _ => 1 * b from
        funext fun p => by simp, PathTransport.gauge_mul_const, PathTransport.gauge_one,
      M.restricts_out]
  twisted x hx := (M.twisted x hx).gauge _

/-- The flip at the incoming end. -/
abbrev flipIn (M : SpinLinkedBordism S T) : SpinLinkedBordism S T := M.flipEnds (-1) 1

/-- The flip at the outgoing end. -/
abbrev flipOut (M : SpinLinkedBordism S T) : SpinLinkedBordism S T := M.flipEnds 1 (-1)

/-- Structures on one linked bordism that are isomorphic relative to the ends are equivalent. -/
theorem isEquivalent_of_isPullback_id (M : SpinLinkedBordism S T)
    {q : RigidSpinStructure M.freeOrientation} {hi ho ht}
    (h : q.IsPullback id M.spin M.freeEndFrames) :
    (⟨M.toLinkedBordism, q, hi, ho, ht⟩ : SpinLinkedBordism S T).IsEquivalent M :=
  ⟨rfl, Diffeomorph.refl _ _ _, fun _ h => h, _root_.Manifold.Orientation.Preserves.id _,
    fun _ => .rfl, fun _ => .rfl, by
      show tangentMap (collarModel 2) (collarModel 2) id '' M.link.support = _
      rw [tangentMap_id, image_id],
    h⟩

/-- Marks with one quotient give equivalent bordisms. -/
theorem flipEnds_isEquivalent (M : SpinLinkedBordism S T) {a b a' b' : ℤˣ}
    (h : a * b = a' * b') : (M.flipEnds a b).IsEquivalent (M.flipEnds a' b') := by
  refine isEquivalent_of_isPullback_id (M.flipEnds a' b')
    (M.toLinkedBordism.isPullback_id_gauge_endMarks M.spin (a * a') ?_ ?_)
  · rw [mul_left_comm, Int.units_mul_self, mul_one]
  · rw [mul_comm a a', ← mul_assoc, mul_comm b' a', ← h, mul_comm a b, mul_assoc,
      Int.units_mul_self, mul_one]

/-- Equal marks at both ends change nothing. -/
theorem flipEnds_self (M : SpinLinkedBordism S T) (a : ℤˣ) :
    (M.flipEnds a a).IsEquivalent M := by
  refine (M.flipEnds_isEquivalent (a' := 1) (b' := 1)
    (by rw [Int.units_mul_self, one_mul])).trans (isEquivalent_of_isPullback_id M ?_)
  rw [LinkedBordism.endMarks_one_one, gauge_one]
  exact isPullback_id _ _

/-- **Flips respect equivalence.** -/
theorem IsEquivalent.flipEnds {M N : SpinLinkedBordism S T} (h : M.IsEquivalent N) (a b : ℤˣ) :
    (M.flipEnds a b).IsEquivalent (N.flipEnds a b) := by
  obtain ⟨hw, φ, hK, hφ, hin, hout, hl, hq⟩ := h
  have hc : ContMDiff (collarModel 2) (collarModel 2) 1 φ := φ.contMDiff.of_le (by simp)
  refine ⟨hw, φ, hK, hφ, hin, hout, hl, hq.gauge_both
    (_root_.Manifold.Orientation.Preserves.opensMap hc hK fun x _ => hφ x)
    (_root_.Manifold.contMDiff_opensMap hc hK) 1 ?_⟩
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · rw [push_inFreeFrame hφ hc hK hin p]
    simp
  · rw [push_outFreeFrame hφ hc hK hout p]
    simp

/-- Flips multiply. -/
theorem flipEnds_flipEnds (M : SpinLinkedBordism S T) (a b a' b' : ℤˣ) :
    ((M.flipEnds a b).flipEnds a' b').IsEquivalent (M.flipEnds (a * a') (b * b')) := by
  refine isEquivalent_of_isPullback_id (M.flipEnds (a * a') (b * b')) ?_
  show ((M.spin.gauge (M.toLinkedBordism.endMarks a b)).gauge
    (M.toLinkedBordism.endMarks a' b')).IsPullback id
      (M.spin.gauge (M.toLinkedBordism.endMarks (a * a') (b * b'))) M.freeEndFrames
  rw [gauge_gauge, show (fun p => M.toLinkedBordism.endMarks a b p *
      M.toLinkedBordism.endMarks a' b' p) = M.toLinkedBordism.endMarks (a * a') (b * b') from
    funext fun p => by
      simp only [LinkedBordism.endMarks, mulIndicator_mul]
      exact mul_mul_mul_comm _ _ _ _]
  exact isPullback_id _ _

/-- **Flips are involutions.** -/
theorem flipIn_flipIn (M : SpinLinkedBordism S T) : M.flipIn.flipIn.IsEquivalent M :=
  (M.flipEnds_flipEnds _ _ _ _).trans
    ((M.flipEnds_isEquivalent (a' := 1) (b' := 1) (by simp)).trans (M.flipEnds_self 1))

/-- **The flips at the two ends agree.** -/
theorem flipIn_flipOut (M : SpinLinkedBordism S T) : M.flipIn.IsEquivalent M.flipOut :=
  M.flipEnds_isEquivalent (mul_comm _ _)

/-- Marks that agree on the middle surface compose. -/
theorem flipEnds_comp (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U) (a b c : ℤˣ) :
    ((M.flipEnds a b).comp (N.flipEnds b c)).IsEquivalent
      ((M.comp N).flipEnds (a * b) (c * b)) := by
  refine isEquivalent_of_isPullback_id ((M.comp N).flipEnds (a * b) (c * b))
    (IsSpinComp.isPullback_id (M := M.flipEnds a b) (N := N.flipEnds b c) ⟨?_, ?_⟩
      (isSpinComp_comp _ _))
  · refine (isSpinComp_comp M N).1.gauge_both (M.preserves_inlFree _) (M.contMDiff_inlFree _) b ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · show M.toLinkedBordism.endMarks a b (M.inFreeFrame p) =
        (M.toLinkedBordism.comp N.toLinkedBordism).endMarks (a * b) (c * b)
          (M.pushInl N.toLinkedBordism (M.inFreeFrame p)) * b
      rw [M.toLinkedBordism.pushInl_inFreeFrame N.toLinkedBordism p,
        LinkedBordism.endMarks_inFreeFrame, LinkedBordism.endMarks_inFreeFrame, mul_assoc,
        Int.units_mul_self, mul_one]
    · show M.toLinkedBordism.endMarks a b (M.outFreeFrame p) =
        (M.toLinkedBordism.comp N.toLinkedBordism).endMarks (a * b) (c * b)
          (M.pushInl N.toLinkedBordism (M.outFreeFrame p)) * b
      rw [LinkedBordism.endMarks_of_notMem _ _ _
        (M.toLinkedBordism.pushInl_outFreeFrame_notMem N.toLinkedBordism p),
        LinkedBordism.endMarks_outFreeFrame, one_mul]
  · refine (isSpinComp_comp M N).2.gauge_both (M.preserves_inrFree _) (M.contMDiff_inrFree _) b ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · show N.toLinkedBordism.endMarks b c (N.inFreeFrame p) =
        (M.toLinkedBordism.comp N.toLinkedBordism).endMarks (a * b) (c * b)
          (M.pushInr N.toLinkedBordism (N.inFreeFrame p)) * b
      rw [← M.toLinkedBordism.pushInl_outFreeFrame N.toLinkedBordism p,
        LinkedBordism.endMarks_of_notMem _ _ _
          (M.toLinkedBordism.pushInl_outFreeFrame_notMem N.toLinkedBordism p),
        LinkedBordism.endMarks_inFreeFrame, one_mul]
    · show N.toLinkedBordism.endMarks b c (N.outFreeFrame p) =
        (M.toLinkedBordism.comp N.toLinkedBordism).endMarks (a * b) (c * b)
          (M.pushInr N.toLinkedBordism (N.outFreeFrame p)) * b
      rw [M.toLinkedBordism.pushInr_outFreeFrame N.toLinkedBordism p,
        LinkedBordism.endMarks_outFreeFrame, LinkedBordism.endMarks_outFreeFrame, mul_assoc,
        Int.units_mul_self, mul_one]

/-- **A flip before a composite is a flip of the composite.** -/
theorem flipIn_comp (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U) :
    (M.comp N).flipIn.IsEquivalent (M.flipIn.comp N) :=
  ((((IsEquivalent.refl M.flipIn).comp (N.flipEnds_self 1).symm).trans
    (flipEnds_comp M N (-1) 1 1)).trans
      ((M.comp N).flipEnds_isEquivalent (a' := -1) (b' := 1) (by simp))).symm

/-- A flip after a composite is a flip of the composite. -/
theorem comp_flipOut (M : SpinLinkedBordism S T) (N : SpinLinkedBordism T U) :
    (M.comp N).flipOut.IsEquivalent (M.comp N.flipOut) :=
  ((((M.flipEnds_self 1).symm.comp (IsEquivalent.refl N.flipOut)).trans
    (flipEnds_comp M N 1 1 (-1))).trans
      ((M.comp N).flipEnds_isEquivalent (a' := 1) (b' := -1) (by simp))).symm

/-- **Flips of disjoint unions are disjoint unions of flips.** -/
theorem flipEnds_sum {S' T' : BordismB.ExtendedSpinSurface} (M : SpinLinkedBordism S T)
    (N : SpinLinkedBordism S' T') (a b : ℤˣ) :
    ((M.flipEnds a b).sum (N.flipEnds a b)).IsEquivalent ((M.sum N).flipEnds a b) := by
  refine isEquivalent_of_isPullback_id ((M.sum N).flipEnds a b)
    (isPullback_id_sum (comap_sum_inl _ _) (comap_sum_inr _ _) ?_ ?_)
  · refine ((comap_sum_inl M N ▸
      _root_.Manifold.RigidSpinStructure.isPullback_comap _ _ _).mono (subset_univ _)).gauge_both
        (M.preserves_sumInlFree _) (M.contMDiff_sumInlFree _) 1 ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · show M.toLinkedBordism.endMarks a b (M.inFreeFrame p) =
        (M.toLinkedBordism.sumOver N.toLinkedBordism).endMarks a b
          (push (M.preserves_sumInlFree _) (M.contMDiff_sumInlFree _) (M.inFreeFrame p)) * 1
      rw [M.toLinkedBordism.push_sumInlFree_inFreeFrame N.toLinkedBordism p,
        LinkedBordism.endMarks_inFreeFrame]
      exact ((mul_one _).trans (LinkedBordism.endMarks_inFreeFrame _ a b _)).symm
    · show M.toLinkedBordism.endMarks a b (M.outFreeFrame p) =
        (M.toLinkedBordism.sumOver N.toLinkedBordism).endMarks a b
          (push (M.preserves_sumInlFree _) (M.contMDiff_sumInlFree _) (M.outFreeFrame p)) * 1
      rw [M.toLinkedBordism.push_sumInlFree_outFreeFrame N.toLinkedBordism p,
        LinkedBordism.endMarks_outFreeFrame]
      exact ((mul_one _).trans (LinkedBordism.endMarks_outFreeFrame _ a b _)).symm
  · refine ((comap_sum_inr M N ▸
      _root_.Manifold.RigidSpinStructure.isPullback_comap _ _ _).mono (subset_univ _)).gauge_both
        (M.preserves_sumInrFree _) (M.contMDiff_sumInrFree _) 1 ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · show N.toLinkedBordism.endMarks a b (N.inFreeFrame p) =
        (M.toLinkedBordism.sumOver N.toLinkedBordism).endMarks a b
          (push (M.preserves_sumInrFree _) (M.contMDiff_sumInrFree _) (N.inFreeFrame p)) * 1
      rw [M.toLinkedBordism.push_sumInrFree_inFreeFrame N.toLinkedBordism p,
        LinkedBordism.endMarks_inFreeFrame]
      exact ((mul_one _).trans (LinkedBordism.endMarks_inFreeFrame _ a b _)).symm
    · show N.toLinkedBordism.endMarks a b (N.outFreeFrame p) =
        (M.toLinkedBordism.sumOver N.toLinkedBordism).endMarks a b
          (push (M.preserves_sumInrFree _) (M.contMDiff_sumInrFree _) (N.outFreeFrame p)) * 1
      rw [M.toLinkedBordism.push_sumInrFree_outFreeFrame N.toLinkedBordism p,
        LinkedBordism.endMarks_outFreeFrame]
      exact ((mul_one _).trans (LinkedBordism.endMarks_outFreeFrame _ a b _)).symm

/-- The flip of a disjoint union is that of the flips. -/
theorem flipIn_sum {S' T' : BordismB.ExtendedSpinSurface} (M : SpinLinkedBordism S T)
    (N : SpinLinkedBordism S' T') :
    (M.sum N).flipIn.IsEquivalent (M.flipIn.sum N.flipIn) :=
  (flipEnds_sum M N (-1) 1).symm

/-- With no frames at the incoming end its flip changes nothing. -/
theorem flipIn_of_isEmpty [IsEmpty S.toExtendedSurface.surface.carrier]
    (M : SpinLinkedBordism S T) : M.flipIn = M := by
  have : IsEmpty (_root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation) :=
    ⟨fun p => isEmptyElim p.1.1⟩
  have h : M.toLinkedBordism.endMarks (-1) 1 = fun _ => 1 := by
    funext p
    simp [LinkedBordism.endMarks, range_eq_empty]
  rcases M with ⟨L, q, hi, ho, ht⟩
  simp only [flipIn, flipEnds, h, gauge_one]

end SpinLinkedBordism

end Canon

end
