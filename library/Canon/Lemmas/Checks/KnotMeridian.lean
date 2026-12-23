/-
The meridian of a knot is the curve on the boundary of a tube that bounds a disc in the tube.
-/
import Canon.Knot.Peripheral
import Canon.Lemmas.FurtherTheory.TorusAction.LoopMatrix
import Canon.Lemmas.FundamentalGroup.TorusGenerators
import Canon.Lemmas.Jordan.TorusCoordinates

/-!
# Meridians bound discs

A meridian of a knot is a curve on the boundary of a neighbourhood of the knot that bounds a disc
inside the neighbourhood (Purcell, *Hyperbolic knot theory*, Definition 11.4).  Curves that bound a
disc on the boundary itself are left out, and the direction of a meridian is free.  The library
defines the meridian of a tube by an explicit loop.  It is the only class of such a curve, up to its
direction.

## Main results

* `Checks.KnotMeridian.map_boundaryTorus_loop`: the class in the knot group of a closed curve on the
  boundary of a tube.
* `Checks.KnotMeridian.eq_meridian_or_inv_iff`: the meridian and its inverse are the classes of the
  curves that bound discs in the tube.
-/

open Topology Metric Knot Knot.IsTube Matrix

noncomputable section

namespace Checks.KnotMeridian

/-- The points of the unit circle as points of the closed unit disc. -/
def rim (z : Circle) : closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩

/-- The loop that runs once along a closed curve of the torus. -/
def loop (c : C(Circle, Circle × Circle)) {p : Circle × Circle} (hp : c 1 = p) : Path p p where
  toFun t := c (Circle.exp (2 * Real.pi * t))
  continuous_toFun := by fun_prop
  source' := by simp [hp]
  target' := by simp [hp]

variable {M : Type*} [TopologicalSpace M] {K : Set M} {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- The class of a closed curve on the boundary of a tube: it contains the parallel and the meridian
as often as the curve winds around the two factors of the torus. -/
theorem map_boundaryTorus_loop (h : IsTube K ν) (c : C(Circle, Circle × Circle))
    {p : Circle × Circle} (hp : c 1 = p) :
    FundamentalGroup.map h.boundaryTorus p
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop c hp))) =
      h.parallel p ^ Torus.loopClass c 0 * h.meridian p ^ Torus.loopClass c 1 := by
  obtain ⟨F, hF⟩ := Circle.exists_lift (ContinuousMap.fst.comp c)
  obtain ⟨G, hG⟩ := Circle.exists_lift (ContinuousMap.snd.comp c)
  have hF1 := Circle.lift_add_two_pi F.continuous hF 0
  have hG1 := Circle.lift_add_two_pi G.continuous hG 0
  have hT := (FundamentalGroup.torusEquiv_apply_eq_iff (loop c hp)
    ⟨fun t => F (2 * Real.pi * t), by fun_prop⟩ ⟨fun t => G (2 * Real.pi * t), by fun_prop⟩
    (fun _ => hF _) (fun _ => hG _) (Torus.loopClass c 0) (Torus.loopClass c 1)).2
    ⟨by simpa [Torus.loopClass_zero] using hF1, by simpa [Torus.loopClass_one] using hG1⟩
  rw [FundamentalGroup.torus_eq_zpow_mul_zpow_torusEquiv p.1 p.2 (torusParallelLoop p)
    (torusMeridianLoop p) (fun _ => rfl) (fun _ => rfl)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop c hp))), hT, map_mul, map_zpow,
    map_zpow]
  rfl

/-- **A meridian bounds a disc in the tube.**  An element of the knot group at a point of the
boundary of a tube is the meridian or its inverse exactly when it is the class of an embedded
circle through this point on the boundary torus that is not contractible there and is the boundary
of an embedded disc inside the tube. -/
theorem eq_meridian_or_inv_iff (h : IsTube K ν) (p : Circle × Circle)
    (x : FundamentalGroup ↥Kᶜ (h.boundaryTorus p)) :
    x = h.meridian p ∨ x = (h.meridian p)⁻¹ ↔
      ∃ (c : C(Circle, Circle × Circle)) (hp : c 1 = p),
        Function.Injective c ∧ ¬ c.Nullhomotopic ∧
        (∃ D : closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧ Set.range D ⊆ Set.range ν ∧
          ∀ z, D (rim z) = ν (torusInclusion (c z))) ∧
        x = FundamentalGroup.map h.boundaryTorus p
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop c hp))) := by
  constructor
  · have key (e : ℤ) (he : e ≠ 0) (Q : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1))
        (hQ : Function.Injective Q) (hrim : ∀ z, Q (rim z) = rim (p.2 * z ^ e)) :
        ∃ (c : C(Circle, Circle × Circle)) (hp : c 1 = p),
          Function.Injective c ∧ ¬ c.Nullhomotopic ∧
          (∃ D : closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧ Set.range D ⊆ Set.range ν ∧
            ∀ z, D (rim z) = ν (torusInclusion (c z))) ∧
          h.meridian p ^ e = FundamentalGroup.map h.boundaryTorus p
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loop c hp))) := by
      let c : C(Circle, Circle × Circle) :=
        ⟨fun z => (p.1, p.2 * z ^ e), by have := continuous_zpow (G := Circle) e; fun_prop⟩
      have hc : Torus.loopClass c = ![0, e] := by
        have h1 : Circle.degree (ContinuousMap.fst.comp c) = 0 := Circle.degree_const p.1
        have h2 : Circle.degree (ContinuousMap.snd.comp c) = e := by
          have := Circle.degree_zpow_mul_zpow (ContinuousMap.const Circle p.2)
            (ContinuousMap.id Circle) 1 e
          rw [Circle.degree_const, Circle.degree_id, mul_zero, zero_add, mul_one] at this
          refine (congrArg Circle.degree (ContinuousMap.ext fun z => ?_)).trans this
          simp [c]
        rw [Torus.loopClass, h1, h2]
      refine ⟨c, by simp [c], fun z w hzw => ?_, fun hn => he ?_,
        ⟨fun v => ν (p.1, Q v), h.1.comp ?_, ?_, fun z => ?_⟩, ?_⟩
      · have hzw' : rim z = rim w := hQ (by rw [hrim, hrim]; exact congrArg (rim ·.2) hzw)
        exact Circle.ext (congrArg (fun v : closedBall (0 : ℂ) 1 => (v : ℂ)) hzw')
      · rw [← Torus.loopClass_eq_zero_iff, hc] at hn
        exact congrFun hn 1
      · exact (Continuous.isClosedEmbedding (by fun_prop) fun v w hvw =>
          hQ (congrArg Prod.snd hvw)).isEmbedding
      · rintro _ ⟨v, rfl⟩
        exact ⟨_, rfl⟩
      · exact congrArg (fun v => ν (p.1, v)) (hrim z)
      · rw [map_boundaryTorus_loop, hc]
        simp
    rintro (rfl | rfl)
    · simpa using key 1 one_ne_zero ⟨fun v => ⟨p.2 * v, mem_closedBall_zero_iff.2 (by
          simpa only [norm_mul, Circle.norm_coe, one_mul] using mem_closedBall_zero_iff.1 v.2)⟩,
        by fun_prop⟩
        (fun v w hvw => Subtype.ext (mul_left_cancel₀ (Circle.coe_ne_zero p.2)
          (congrArg Subtype.val hvw))) fun z => by simp [rim]
    · simpa using key (-1) (by norm_num)
        ⟨fun v => ⟨p.2 * (starRingEnd ℂ) v, mem_closedBall_zero_iff.2 (by
          simpa only [norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj] using
            mem_closedBall_zero_iff.1 v.2)⟩, by fun_prop⟩
        (fun v w hvw => Subtype.ext ((starRingEnd ℂ).injective
          (mul_left_cancel₀ (Circle.coe_ne_zero p.2) (congrArg Subtype.val hvw)))) fun z => by
          simp [rim, ← Circle.coe_inv_eq_conj]
  · rintro ⟨c, hp, hi, hess, ⟨D, hD, hDν, hDc⟩, rfl⟩
    have h0 : Torus.loopClass c 0 = 0 := by
      choose d hd using fun v => hDν (Set.mem_range_self v)
      have hdc : Continuous d := h.1.isInducing.continuous_iff.2 (by
        rw [show ν ∘ d = D from funext hd]
        exact hD.continuous)
      have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
        (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
      let f : C(closedBall (0 : ℂ) 1, Circle) := ⟨fun v => (d v).1, by fun_prop⟩
      let r : C(Circle, closedBall (0 : ℂ) 1) := ⟨rim, by unfold rim; fun_prop⟩
      have hf : ContinuousMap.fst.comp c = f.comp r := ContinuousMap.ext fun z =>
        (congrArg Prod.fst (h.1.injective ((hd (rim z)).trans (hDc z)))).symm
      rw [Torus.loopClass_zero, Circle.degree_eq_zero_iff_nullhomotopic, hf]
      simpa using ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_left r).comp_right f
    have h1 : IsUnit (Torus.loopClass c 1) := by
      obtain ⟨T, hT⟩ := Jordan.exists_homeomorph_torus_meridian c.continuous hi hess
      have hTc : (T.symm : C(Circle × Circle, Circle × Circle)).comp c = Torus.loopFst :=
        ContinuousMap.ext fun z => T.symm_apply_eq.2 (hT z).symm
      have h2 := congrFun (Torus.loopClass_comp (T.symm : C(Circle × Circle, Circle × Circle)) c) 0
      rw [hTc, Torus.loopClass_loopFst, mulVec, dotProduct, Fin.sum_univ_two, h0] at h2
      exact IsUnit.of_mul_eq_one_right _ (by simpa using h2.symm)
    rw [map_boundaryTorus_loop, h0]
    rcases Int.isUnit_iff.1 h1 with h1 | h1 <;> simp [h1]

end Checks.KnotMeridian
