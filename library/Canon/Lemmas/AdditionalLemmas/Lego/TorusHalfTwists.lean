/-
Half twists of the pair of pants of the torus with one hole acting on loops.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.TorusBoundary

/-!
# Half twists of the torus with one hole on loops

A braiding move of the torus with one hole is a half twist in a chart of the pair of pants between
the curve and the boundary.  What it does to loops depends on which circle of the chart lies over
the boundary only.

## Main results

* `AdditionalLemmas.Lego.loopAction_outer`, `AdditionalLemmas.Lego.loopAction_left`,
  `AdditionalLemmas.Lego.loopAction_right`: the three cases.
-/

open scoped Manifold ContDiff unitInterval
open Set Surface Surface.Planar
open BordismPresentation BordismPresentation.OneHoledTorus
open StableMappingClass (mapClass mapClass_trans mapClass_symm)
open Path.Homotopic.Quotient (trans_assoc symm_trans_trans symm_trans_eq symm_symm_eq)

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding arc

variable {f : C(closedPants, Body)} {k : homeoGroup eSurface.orientation (∅ : Set Body)}

/-- The loop of a hole which lies over the curve. -/
theorem exists_mapClass_eq_coreClass {p : closedPants} (hp : f p = basePoint) (γ : Path p p)
    (h : ∀ t, f (γ t) ∈ curve) : ∃ i : ℤ, mapClass f hp hp (.mk γ) =
      (show FundamentalGroup Body basePoint from coreClass) ^ i :=
  exists_mk_eq_coreClass ((γ.map f.continuous).cast hp.symm hp.symm) h

/-- The half twist which fixes the boundary of the surface. -/
theorem loopAction_outer (hp : (k : Body ≃ₜ Body) basePoint = basePoint)
    (hc : (k : Body ≃ₜ Body) '' curve = curve) (hl : f left = basePoint) (hr : f right = basePoint)
    (ho : f outer = chart outerPoint) (hL : ∀ t, f (leftLoop t) ∈ curve)
    (hR : ∀ t, f (rightLoop t) ∈ curve) (hLO : mapClass f hl ho (.mk leftOuter) = leftArc)
    (hRO : mapClass f hr ho (.mk rightOuter) = rightArc)
    (hA : mapClass ((k : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer leftArc = mapClass f hr ho
      (mapClass halfTwistMap halfTwistMap_left halfTwistMap_outer (.mk leftOuter)))
    (hB : mapClass ((k : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer rightArc = mapClass f hl ho
      (mapClass halfTwistMap halfTwistMap_right halfTwistMap_outer (.mk rightOuter))) :
    loopAction k seamClass = seamClass⁻¹ * curveClass⁻¹ ∧ loopAction k curveClass =
      curveClass * seamClass * curveClass⁻¹ * seamClass⁻¹ * curveClass⁻¹ := by
  obtain ⟨i, hi⟩ := exists_mapClass_eq_coreClass hl leftLoop hL
  obtain ⟨j, hj⟩ := exists_mapClass_eq_coreClass hr rightLoop hR
  obtain ⟨e, he⟩ := exists_mapClass_coreClass hp hc
  set O : FundamentalGroup Body (chart outerPoint) := mapClass f ho ho (.mk outerLoop) with hO'
  have hO : O = seamClass * curveClass ^ i * seamClass⁻¹ * curveClass ^ j := by
    rw [hO', mk_outerLoop, mapClass_trans _ _ hr, mapClass_trans _ _ hr, mapClass_trans _ _ ho,
      mapClass_trans _ _ hl, mapClass_trans _ _ hl, mapClass_symm, mapClass_symm, hi, hj, hLO, hRO]
    refine product_eq_offset.trans ?_
    rw [offset_rightArc, offset_leftArc, carried_coreClass, carried_coreClass, one_mul, inv_one,
      mul_one]
  rw [mapClass_halfTwist_leftOuter, hRO] at hA
  rw [mapClass_halfTwist_rightOuter, mapClass_trans _ _ hl, mapClass_trans _ _ ho, mapClass_symm,
    hi, hLO] at hB
  have hB' : offset (mapClass ((k : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer rightArc) =
      curveClass ^ (-j) * seamClass := by
    rw [hB, offset_trans, carried_coreClass]
    refine (congrArg (· * _) (offset_trans_loop (l := O⁻¹))).trans ?_
    rw [hO, offset_leftArc]
    group
  obtain ⟨hs, hx⟩ := loopAction_of_arcs (hp := hp)
  have hs' := hs.trans symm_trans_eq_offset
  rw [hA, hB', offset_rightArc, one_mul] at hs'
  have hx' := hx.trans conj_eq_offset
  rw [he, carried_coreClass, hB'] at hx'
  have key := loopAction_commutator k
  rw [hs', hx'] at key
  obtain ⟨h1, h2, h3⟩ := eq_of_conj_eq (a := e - j) (b := -e) (c := j) (by
    rw [← key]
    group)
  obtain rfl : e = -1 := by omega
  subst h3
  rw [hs', hx']
  constructor <;> group

/-- The seam on the right around the triangle. -/
theorem mk_rightOuter_eq : (Path.Homotopic.Quotient.mk rightOuter) =
    (Path.Homotopic.Quotient.mk leftRight).symm.trans (.mk leftOuter) := by
  rw [← mk_leftRight_trans, symm_trans_trans]

/-- The half twist which fixes a side of the curve, with the left hole at the boundary. -/
theorem loopAction_left (hp : (k : Body ≃ₜ Body) basePoint = basePoint)
    (hc : (k : Body ≃ₜ Body) '' curve = curve) (hl : f left = chart outerPoint)
    (hr : f right = basePoint) (ho : f outer = basePoint) (hO : ∀ t, f (outerLoop t) ∈ curve)
    (hR : ∀ t, f (rightLoop t) ∈ curve)
    (hRL : mapClass f hr hl (Path.Homotopic.Quotient.mk leftRight).symm = leftArc)
    (hOL : mapClass f ho hl (Path.Homotopic.Quotient.mk leftOuter).symm = rightArc)
    (hA : mapClass ((k : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer leftArc = mapClass f ho hl
      (mapClass halfTwistMap halfTwistMap_right halfTwistMap_outer (.mk rightOuter)).symm)
    (hB : mapClass ((k : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer rightArc = mapClass f hr hl
      (mapClass halfTwistMap halfTwistMap_left halfTwistMap_right (.mk leftRight))) :
    loopAction k seamClass = seamClass * curveClass * seamClass⁻¹ * curveClass⁻¹ * seamClass⁻¹ ∧
      loopAction k curveClass = seamClass * curveClass⁻¹ * seamClass⁻¹ := by
  obtain ⟨i, hi⟩ := exists_mapClass_eq_coreClass ho outerLoop hO
  obtain ⟨j, hj⟩ := exists_mapClass_eq_coreClass hr rightLoop hR
  obtain ⟨e, he⟩ := exists_mapClass_coreClass hp hc
  have hLO : mapClass f hl ho (.mk leftOuter) = rightArc.symm := by
    rw [← hOL, mapClass_symm, symm_symm_eq]
  have hLR : mapClass f hl hr (.mk leftRight) = leftArc.symm := by
    rw [← hRL, mapClass_symm, symm_symm_eq]
  set L : FundamentalGroup Body (chart outerPoint) := mapClass f hl hl (.mk leftLoop) with hL'
  have hRO : mapClass f hr ho (.mk rightOuter) = leftArc.trans rightArc.symm := by
    rw [mk_rightOuter_eq, mapClass_trans _ _ hl, hRL, hLO]
  have hL : curveClass ^ i = L * (seamClass * curveClass ^ j * seamClass⁻¹) := by
    rw [← carried_coreClass i, ← hi, mk_outerLoop, mapClass_trans _ _ hr, mapClass_trans _ _ hr,
      mapClass_trans _ _ ho, mapClass_trans _ _ hl, mapClass_trans _ _ hl, mapClass_symm,
      mapClass_symm, hj, hRO, hLO, ← offset_leftArc, ← carried_coreClass j, ← conj_eq_offset]
    show _ = (leftArc.symm.trans (Path.Homotopic.Quotient.trans
      ((show FundamentalGroup Body basePoint from coreClass) ^ j) leftArc)).trans L
    simp only [carried, symm_trans_eq, symm_symm_eq, trans_assoc, symm_trans_trans]
    rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  rw [mapClass_halfTwist_rightOuter, mapClass_symm, mapClass_trans _ _ hl, mapClass_trans _ _ ho,
    mapClass_symm, hLO, hi, symm_trans_eq, symm_trans_eq, symm_symm_eq, symm_symm_eq,
    trans_assoc] at hA
  rw [mapClass_halfTwist_leftRight, mapClass_trans _ _ hr, hj, hRL] at hB
  have hA' : offset (mapClass ((k : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer leftArc) =
      L⁻¹ * curveClass ^ i := by
    rw [hA, offset_trans, carried_coreClass]
    refine (congrArg (· * _) (offset_trans_loop (l := L⁻¹))).trans ?_
    rw [offset_rightArc, mul_one]
  have hB' : offset (mapClass ((k : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer rightArc) =
      seamClass * curveClass ^ j := by
    rw [hB, offset_trans, carried_coreClass, offset_leftArc]
  have hL₁ : L = curveClass ^ i * seamClass * curveClass ^ (-j) * seamClass⁻¹ := by
    rw [hL]
    group
  obtain ⟨hs, hx⟩ := loopAction_of_arcs (hp := hp)
  have hs' := hs.trans symm_trans_eq_offset
  rw [hA', hB', hL₁] at hs'
  have hx' := hx.trans conj_eq_offset
  rw [he, carried_coreClass, hB'] at hx'
  have key := loopAction_commutator k
  rw [hs', hx'] at key
  obtain ⟨h1, h2, h3⟩ := eq_of_conj_eq' (a := j) (b := e) (c := -j - e) (by
    have := congrArg (fun g => seamClass⁻¹ * g * seamClass) key
    refine Eq.trans ?_ (this.trans ?_) <;> group)
  subst h1 h2
  rw [hs', hx']
  constructor <;> group

/-- The half twist which fixes a side of the curve, with the right hole at the boundary. -/
theorem loopAction_right (hp : (k : Body ≃ₜ Body) basePoint = basePoint)
    (hc : (k : Body ≃ₜ Body) '' curve = curve) (hl : f left = basePoint)
    (hr : f right = chart outerPoint) (ho : f outer = basePoint) (hO : ∀ t, f (outerLoop t) ∈ curve)
    (hL : ∀ t, f (leftLoop t) ∈ curve) (hR : ∀ t, f (rightLoop t) ∈ (𝓡∂ 2).boundary Body)
    (hOR : mapClass f ho hr (Path.Homotopic.Quotient.mk rightOuter).symm = leftArc)
    (hLR : mapClass f hl hr (.mk leftRight) = rightArc)
    (hA : mapClass ((k : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer leftArc = mapClass f hl hr
      (mapClass halfTwistMap halfTwistMap_left halfTwistMap_right (.mk leftRight)).symm)
    (hB : mapClass ((k : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer rightArc = mapClass f ho hr
      (mapClass halfTwistMap halfTwistMap_left halfTwistMap_outer (.mk leftOuter)).symm) :
    loopAction k seamClass = seamClass * curveClass * seamClass⁻¹ * curveClass⁻¹ * seamClass⁻¹ ∧
      loopAction k curveClass = seamClass * curveClass⁻¹ * seamClass⁻¹ := by
  obtain ⟨i, hi⟩ := exists_mapClass_eq_coreClass ho outerLoop hO
  obtain ⟨j, hj⟩ := exists_mapClass_eq_coreClass hl leftLoop hL
  obtain ⟨e, he⟩ := exists_mapClass_coreClass hp hc
  have hRO : mapClass f hr ho (.mk rightOuter) = leftArc.symm := by
    rw [← hOR, mapClass_symm, symm_symm_eq]
  have hLO : mapClass f hl ho (.mk leftOuter) = rightArc.trans leftArc.symm := by
    rw [← mk_leftRight_trans, mapClass_trans _ _ hr, hLR, hRO]
  set R : FundamentalGroup Body (chart outerPoint) := mapClass f hr hr (.mk rightLoop) with hR'
  have hfix : loopAction k R = R :=
    loopAction_of_mem_boundary k ((rightLoop.map f.continuous).cast hr.symm hr.symm) hR
  have h1 : seamClass * curveClass ^ i * seamClass⁻¹ = curveClass ^ j * R := by
    rw [← carried_coreClass i, ← offset_leftArc, ← conj_eq_offset, ← hi, mk_outerLoop,
      mapClass_trans _ _ hr, mapClass_trans _ _ hr,
      mapClass_trans _ _ ho, mapClass_trans _ _ hl, mapClass_trans _ _ hl, mapClass_symm,
      mapClass_symm, hj, hRO, hLO, ← carried_coreClass j]
    show _ = R.trans (rightArc.symm.trans (Path.Homotopic.Quotient.trans
      ((show FundamentalGroup Body basePoint from coreClass) ^ j) rightArc))
    simp only [symm_trans_eq, symm_symm_eq, trans_assoc, symm_trans_trans]
    rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  have hR₁ : R = curveClass ^ (-j) * seamClass * curveClass ^ i * seamClass⁻¹ := by
    rw [zpow_neg, mul_assoc, mul_assoc, ← mul_assoc seamClass, h1, inv_mul_cancel_left]
  rw [mapClass_halfTwist_leftOuter, hOR] at hB
  rw [mapClass_halfTwist_leftRight, symm_trans_eq, symm_symm_eq, mapClass_trans _ _ hr,
    mapClass_symm, hLR] at hA
  have hA' : offset (mapClass ((k : Body ≃ₜ Body) : C(Body, Body)) hp apply_outer leftArc) =
      R⁻¹ := by
    rw [hA]
    refine (offset_trans_loop (l := R⁻¹)).trans ?_
    rw [offset_rightArc, mul_one]
  obtain ⟨hs, hx⟩ := loopAction_of_arcs (hp := hp)
  have hs' := hs.trans symm_trans_eq_offset
  rw [hA', hB, offset_leftArc, hR₁] at hs'
  have hx' := hx.trans conj_eq_offset
  rw [he, carried_coreClass, hB, offset_leftArc] at hx'
  have key := loopAction_commutator k
  rw [hs', hx'] at key
  obtain ⟨h2, h3, -⟩ := eq_of_conj_eq' (a := -i) (b := e) (c := i - e) (by
    have := congrArg (fun g => seamClass⁻¹ * g * seamClass) key
    refine Eq.trans ?_ (this.trans ?_) <;> group)
  obtain rfl : i = -1 := by omega
  subst h3
  have hx₁ : loopAction k curveClass ^ (-j) = seamClass * curveClass ^ j * seamClass⁻¹ := by
    rw [hx', conj_zpow]
    group
  rw [hR₁, map_mul, map_mul, map_mul, map_zpow, map_zpow, map_inv, hx₁, hs', hx'] at hfix
  have h4 := eq_zero_of_conj_eq (a := j + 1) (b := -j - 1) (by
    have := congrArg (fun g => g * (curveClass * seamClass * curveClass⁻¹ * seamClass⁻¹)⁻¹) hfix
    refine Eq.trans ?_ (this.trans ?_) <;> group)
  obtain rfl : j = -1 := by omega
  rw [hs', hx']
  constructor <;> group

end AdditionalLemmas.Lego
