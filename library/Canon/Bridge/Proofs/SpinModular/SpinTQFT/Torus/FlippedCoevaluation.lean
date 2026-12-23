/-
The coevaluation followed by the flip of its first factor.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Evaluation
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Flips
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.BordismMorphism
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Marks

/-!
# The flipped coevaluation

The coevaluation followed by the flip of its first factor is the bent cylinder with the marks
changed over the time one: the turns still have transport one and the track has transport `-1`.

## Main results

* `BordismB.IsBentProduct.exists_flippedCoevaluation`
* `BordismB.IsBentProduct.trackValue_eq_one`
-/

open scoped Manifold ContDiff Topology
open Module Set Function CategoryTheory MonoidalCategory Manifold.OrientedFrameBundle
open BordismB.ExtendedSpinSurface (homMk_eq_iff flips)
open Canon (SpinLinkedBordism)
open Canon.SpinLinkedBordism (idCylinder)

noncomputable section

namespace BordismB.IsBentProduct

variable {S : ExtendedSpinSurface}
  {q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation}

/-- The tracks of a bent product have transport one. -/
theorem trackValue_eq_one (hb : IsBentProduct S.spin q)
    (p : Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation) :
    trackValue q p = 1 :=
  (hb.1.toFun_cylinderFrame (Path.refl p)
    (Canon.SpinLinkedBordism.timeToOne (⟨0, by simp⟩ : Icc (0 : ℝ) 1))).trans (S.spin.map_refl p)

/-- **The coevaluation followed by the flip of its first factor.** -/
theorem exists_flippedCoevaluation (hb : IsBentProduct S.spin q) :
    ∃ (q' : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation)
      (W : ExtendedSpinBordism ExtendedSpinSurface.empty (S.disjointUnion S.reverse)) (h₀ : _) (h₁ : _),
      W = ⟨ExtendedBordismB.coevaluation S.toExtendedSurface, q', h₀, h₁⟩ ∧
      W.toHom = (ExtendedSpinBordism.coevaluation hb).toHom ≫ flips.app S ▷ S.reverse ∧
      (∀ z, turnValue q' z = 1) ∧ (∀ p, trackValue q' p = -1) ∧
      q'.transport.comap (timeFrame _ ⟨0, by simp⟩) = S.spin.transport := by
  let M := S.toExtendedSurface.surface
  let B := (cylinder M).bendIn
  let u : (S.disjointUnion S.reverse).toExtendedSurface.surface.carrier → ℤˣ :=
    Sum.elim (fun _ => -1) fun _ => 1
  have hu : IsLocallyConstant u :=
    (IsLocallyConstant.iff_continuous u).2 (continuous_const.sumElim continuous_const)
  have hinj : Injective fun y => B.outCollar (Manifold.halfLineMk 0, y) := fun a b h =>
    (Prod.ext_iff.1 (B.injective_outCollar h)).2
  let k : Manifold.OrientedFrameBundle (cylinder M).orientation → ℤˣ := fun p =>
    extend (fun y => B.outCollar (Manifold.halfLineMk 0, y)) u (fun _ => 1) p.1.1
  have hk : ∀ (p : Manifold.OrientedFrameBundle (cylinder M).orientation) y,
      p.1.1 = B.outCollar (Manifold.halfLineMk 0, y) → k p = u y := fun p y e => by
    show extend _ _ _ p.1.1 = _
    rw [e]
    exact hinj.extend_apply _ _ _
  let C := ExtendedSpinBordism.coevaluation hb
  have hout : B.IsSpinRestriction B.outCollar (-1) (q.gauge k)
      (S.disjointUnion S.reverse).spin := by
    intro p₁ p₂ γ
    obtain ⟨a, b, γ', hγ', hv⟩ := C.restricts_out p₁ p₂ γ
    refine ⟨a, b, γ', hγ', Eq.trans ?_ hv⟩
    have h : ∀ t, k (γ' t) = u (γ t).1.1 := fun t => hk _ _ (hγ' t).1
    have hab : u (γ 0).1.1 = u (γ 1).1.1 :=
      (hu.comp_continuous ((proj (o := (S.disjointUnion S.reverse).toExtendedSurface.surface.orientation)
        ).continuous.comp γ.continuous)).apply_eq_of_isPreconnected isPreconnected_univ
          (mem_univ (0 : unitInterval)) (mem_univ 1)
    have ha : k a = k b := (congrArg k γ'.source).symm.trans
      ((h 0).trans (hab.trans ((h 1).symm.trans (congrArg k γ'.target))))
    show (k a)⁻¹ * q.toFun γ' * k b = _
    rw [ha, mul_comm (k b)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    rfl
  let W : ExtendedSpinBordism ExtendedSpinSurface.empty (S.disjointUnion S.reverse) :=
    ⟨ExtendedBordismB.coevaluation S.toExtendedSurface, q.gauge k,
      haveI : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
        ExtendedSurface.isEmpty_surface_empty
      isSpinRestriction_of_isEmpty _ _ _ _ _, hout⟩
  have hk₀ : ∀ p, k (timeFrame M ⟨0, by simp⟩ p) = 1 := fun p =>
    hk _ (Sum.inr p.1.1) (isEndFrame_cylinderFrame_zero p).1
  have hk₁ : ∀ p, k (timeFrame M ⟨1, by simp⟩ p) = -1 := fun p =>
    hk _ (Sum.inl p.1.1) (isEndFrame_cylinderFrame_one p).1
  refine ⟨q.gauge k, W, W.restricts_in, W.restricts_out, rfl, ?_, fun z => ?_, fun p => ?_, ?_⟩
  · -- the marks move to the coevaluation
    let C' := C.toLinked
    have e₁ : ((idCylinder S).flipIn.sum (idCylinder S.reverse)).IsEquivalent
        ((idCylinder (S.disjointUnion S.reverse)).markIn hu) :=
      (((idCylinder S).markIn_const (-1)).symm.sum
        (((idCylinder S.reverse).markIn_const 1).trans
          ((idCylinder S.reverse).flipEnds_self 1)).symm).trans
        (((idCylinder S).markIn_sum (idCylinder S.reverse) _ _ hu (fun _ => rfl)
          fun _ => rfl).trans ((SpinLinkedBordism.idCylinder_sum S S.reverse).markIn hu))
    have e₂ : W.toLinked.IsEquivalent (C'.markOut hu) := by
      refine SpinLinkedBordism.isEquivalent_of_isPullback_id (C'.markOut hu) ?_
      have e : W.toLinked.spin = C'.spin.gauge (fun a => k (C.toExtendedBordismB.backFrame a)) :=
        Manifold.RigidSpinStructure.transport_injective (PathTransport.comap_gauge _ _ _)
      have h := SpinLinkedBordism.isPullback_id_gauge_of_eqOn C'
        (g := fun a => k (C.toExtendedBordismB.backFrame a))
        (g' := C'.toLinkedBordism.outMark u) (by
          rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
          · exact (ExtendedSurface.isEmpty_surface_empty.false p.1.1).elim
          · rw [Canon.LinkedBordism.outMark_outFreeFrame]
            exact hk _ _ (ExtendedBordismB.isEndFrame_backFrame_out _ p).1)
      rw [← e] at h
      exact h
    refine (homMk_eq_iff.2 e₂).trans ?_
    show _ = ExtendedSpinSurface.homMk C' ≫ ExtendedSpinSurface.homMk ((idCylinder S).flipIn.sum
      (idCylinder S.reverse))
    rw [homMk_eq_iff.2 e₁, ExtendedSpinSurface.homMk_comp_homMk]
    exact homMk_eq_iff.2 ((SpinLinkedBordism.comp_idCylinder _).symm.trans
      (C'.markOut_comp _ hu))
  · show (k _)⁻¹ * q.transport.toFun ((turnHomotopy M z.1).evalAt z.2) * k _ = 1
    rw [show q.transport.toFun ((turnHomotopy M z.1).evalAt z.2) = 1 from hb.2 z, mul_one]
    refine (congrArg (fun a => a⁻¹ * k (bentTimeFrame M z.1 z.2)) ?_).trans (inv_mul_cancel _)
    show extend _ _ _ _ = extend _ _ _ _
    refine congrArg (extend _ _ _) ?_
    show ((timeFrame M z.1) (reverseFrame M z.2)).1.1 = (bentFrame M (z.1, z.2)).1.1
    rw [bentFrame_apply]
    rfl
  · show (k (timeFrame M ⟨0, by simp⟩ p))⁻¹ * trackValue q p * k (timeFrame M ⟨1, by simp⟩ p) = -1
    rw [hk₀, hk₁, hb.trackValue_eq_one, inv_one, one_mul, one_mul]
  · rw [Manifold.RigidSpinStructure.transport_gauge, PathTransport.comap_gauge,
      show k ∘ timeFrame M ⟨0, by simp⟩ = fun _ => 1 from funext hk₀, PathTransport.gauge_one]
    exact hb.1.comap_timeFrame _

end BordismB.IsBentProduct

end
