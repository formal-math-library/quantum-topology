/-
Tests for disjoint unions of stratified manifolds and bordisms.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.DisjointUnion
import Canon.Geometry.Manifold.Stratified.Oriented.Collared.Sanity
import Canon.Lemmas.OrientedStratified.DisjointUnion

/-!
# Disjoint unions

Each summand keeps strata, orientations, interior, connections and ends; the union of two
cylinders is the cylinder of the union. The union has the empty manifold as unit, is symmetric and
associative, descends to equivalence classes and commutes with gluing. Two pairs of points make
four points, two circles are not connected, and exchanging the outgoing ends in one summand
gives a union that is not equivalent to the union of the cylinders.
-/

noncomputable section

namespace OrientedStratified.DisjointUnionSanity

open Set Filter Topology TopologicalSpace

universe u

variable {n : ℕ} {M N M' N' : Closed.{u} n}

theorem summands_keep_orientations (x : M.carrier) (y : N.carrier) :
    M.strat.IsOrientedIsoAt (M.sum N).strat Sum.inl x ∧
      N.strat.IsOrientedIsoAt (M.sum N).strat Sum.inr y :=
  ⟨Stratification.isOrientedIsoAt_inl x, Stratification.isOrientedIsoAt_inr y⟩

theorem summands_keep_strata (j : ℕ) (x : M.carrier) (y : N.carrier) :
    (Sum.inl x ∈ (M.sum N).strat.stratum j ↔ x ∈ M.strat.stratum j) ∧
      (Sum.inr y ∈ (M.sum N).strat.stratum j ↔ y ∈ N.strat.stratum j) :=
  ⟨Stratification.mem_stratum_iff
      (Stratification.isOrientedIsoAt_inl x).2.1.self_of_nhds j,
    Stratification.mem_stratum_iff
      (Stratification.isOrientedIsoAt_inr y).2.1.self_of_nhds j⟩

theorem bordism_summands (W : Bord M N) (W' : Bord M' N') (x : W.carrier) (z : W'.carrier) :
    (Sum.inl x ∈ (W.sum W').strat.interior ↔ x ∈ W.strat.interior) ∧
      (Sum.inr z ∈ (W.sum W').strat.interior ↔ z ∈ W'.strat.interior) ∧
      W.strat.IsOrientedIsoAt (W.sum W').strat Sum.inl x ∧
      W'.strat.IsOrientedIsoAt (W.sum W').strat Sum.inr z :=
  ⟨Bord.mem_interior_inl W W' x, Bord.mem_interior_inr W W' z,
    Stratification.isOrientedIsoAt_inl x, Stratification.isOrientedIsoAt_inr z⟩

theorem ends_side_by_side (W : Bord M N) (W' : Bord M' N') (y : M.carrier) (y' : M'.carrier)
    (z : N.carrier) (z' : N'.carrier) (t : (Ici 0 : Set ℝ)) :
    (W.sum W').inCollar.toFun (Sum.inl y, t) = Sum.inl (W.inCollar.toFun (y, t)) ∧
      (W.sum W').inCollar.toFun (Sum.inr y', t) = Sum.inr (W'.inCollar.toFun (y', t)) ∧
      (W.sum W').outCollar.toFun (Sum.inl z, t) = Sum.inl (W.outCollar.toFun (z, t)) ∧
      (W.sum W').outCollar.toFun (Sum.inr z', t) = Sum.inr (W'.outCollar.toFun (z', t)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In a union, an incoming and an outgoing point of one summand are connected just when they are
connected in that summand. -/
theorem summands_keep_connections (W W' : Bord M N) (y : M.carrier) (z : N.carrier) :
    (W.sum W').outCollar.toFun (Sum.inl z, halfLineZero) ∈
        connectedComponent ((W.sum W').inCollar.toFun (Sum.inl y, halfLineZero)) ↔
      W.outCollar.toFun (z, halfLineZero) ∈
        connectedComponent (W.inCollar.toFun (y, halfLineZero)) :=
  ⟨fun h => (isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl
      (isClopen_range_inl.connectedComponent_subset ⟨_, rfl⟩)).subset_connectedComponent
      mem_connectedComponent h,
    fun h => continuous_inl.mapsTo_connectedComponent _ h⟩

theorem union_of_cylinders :
    ((Bord.cylinder M).sum (Bord.cylinder N)).Equiv (Bord.cylinder (M.sum N)) :=
  Bord.sum_cylinder M N

/-- The empty manifold is a unit, and the union is symmetric and associative, each time by an
isomorphism that preserves all orientations. -/
theorem closed_laws (M N P : Closed.{u} n) :
    Closed.IsIso (M := (Closed.empty n).sum M) (N := M)
        (Homeomorph.emptySum M.carrier (Closed.empty n).carrier) ∧
      Closed.IsIso (M := M.sum (Closed.empty n)) (N := M)
        (Homeomorph.sumEmpty M.carrier (Closed.empty n).carrier) ∧
      Closed.IsIso (M := M.sum N) (N := N.sum M) (Homeomorph.sumComm M.carrier N.carrier) ∧
      Closed.IsIso (M := (M.sum N).sum P) (N := M.sum (N.sum P))
        (Homeomorph.sumAssoc M.carrier N.carrier P.carrier) :=
  ⟨Closed.isIso_emptySum M, Closed.isIso_sumEmpty M, Closed.isIso_sumComm M N,
    Closed.isIso_sumAssoc M N P⟩

/-- Two positive points and two more make four points, all of them `0`-strata. -/
theorem four_points :
    Nat.card (Sanity.twoPoints.sum Sanity.twoPoints).carrier = 4 ∧
      ∀ p, p ∈ (Sanity.twoPoints.sum Sanity.twoPoints).strat.stratum 0 :=
  ⟨show Nat.card (Bool ⊕ Bool) = 4 by simp,
    fun _ => ⟨(Sanity.twoPoints.sum Sanity.twoPoints).strat.skeleton_top.ge trivial,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩

/-- The union of two circles is not connected, so it is no circle. -/
theorem two_circles :
    ¬ PreconnectedSpace (Sanity.circle.sum Sanity.circle).carrier ∧
      PreconnectedSpace Sanity.circle.carrier := by
  refine ⟨fun _ => ?_, ⟨?_⟩⟩
  · have h : Continuous (Sum.elim (fun _ : UnitSphere 1 => false) fun _ : UnitSphere 1 => true) :=
      continuous_const.sumElim continuous_const
    exact Bool.false_ne_true
      (PreconnectedSpace.constant (α := (Sanity.circle.sum Sanity.circle).carrier) inferInstance h
        (x := Sum.inl (Circle.point 0)) (y := Sum.inr (Circle.point 0)))
  · have : IsPreconnected (range Circle.point) :=
      isPreconnected_range Circle.continuous_point
    rwa [range_eq_univ.2 fun p => ⟨_, Circle.eq_point 0 p⟩] at this

/-- The union of bordisms depends on the classes alone and commutes with gluing. -/
theorem bordism_functorial {W V : Bord M N} {W' V' : Bord M' N'} (h : W.Equiv V)
    (h' : W'.Equiv V') {P P' : Closed.{u} n} (X : Bord N P) (X' : Bord N' P') :
    (W.sum W').Equiv (V.sum V') ∧
      ((W.sum W').comp (X.sum X')).Equiv ((W.comp X).sum (W'.comp X')) :=
  ⟨Bord.sum_congr h h', Bord.sum_comp W X W' X'⟩

/-- Up to the isomorphisms of the ends, the union of bordisms is symmetric and associative and
has the empty cylinder as unit. -/
theorem bordism_laws {M'' N'' : Closed.{u} n} (W : Bord M N) (W' : Bord M' N')
    (W'' : Bord M'' N'') :
    ((W.sum W').mapOut _ (Closed.isIso_sumComm N N')).Equiv
        ((W'.sum W).mapIn _ (Closed.isIso_sumComm M M')) ∧
      (((W.sum W').sum W'').mapOut _ (Closed.isIso_sumAssoc N N' N'')).Equiv
        ((W.sum (W'.sum W'')).mapIn _ (Closed.isIso_sumAssoc M M' M'')) ∧
      (((Bord.cylinder (Closed.empty n)).sum W).mapOut _ (Closed.isIso_emptySum N)).Equiv
        (W.mapIn _ (Closed.isIso_emptySum M)) ∧
      ((W.sum (Bord.cylinder (Closed.empty n))).mapOut _ (Closed.isIso_sumEmpty N)).Equiv
        (W.mapIn _ (Closed.isIso_sumEmpty M)) :=
  ⟨Bord.sum_comm W W', Bord.sum_assoc W W' W'', Bord.empty_sum W, Bord.sum_empty W⟩

/-- A union keeps the ends of each summand apart: exchanging the outgoing points of one summand
changes its class. -/
theorem twisted_summand :
    ¬ (Sanity.twistedCylinder.sum (Bord.cylinder Sanity.twoPoints)).Equiv
      ((Bord.cylinder Sanity.twoPoints).sum (Bord.cylinder Sanity.twoPoints)) := by
  rintro ⟨h, -, δ, hδ, hin, hout⟩
  let k : (Bool × unitInterval) ⊕ (Bool × unitInterval) ≃ₜ
      (Bool × unitInterval) ⊕ (Bool × unitInterval) := h
  have h0 : k (.inl (true, 0)) = .inl (true, 0) := by
    have e := Cylinder.collarMap_zero Sanity.twoPoints.toMfd false true
    have := hin (Sum.inl true, halfLineZero) hδ
    change k (.inl (Cylinder.collarMap Sanity.twoPoints.toMfd false (true, Cylinder.zeroLine))) =
      .inl (Cylinder.collarMap Sanity.twoPoints.toMfd false (true, Cylinder.zeroLine)) at this
    rwa [e] at this
  have h1 : k (.inl (true, 1)) = .inl (false, 1) := by
    have e := Cylinder.collarMap_zero Sanity.twoPoints.toMfd true true
    have e' := Cylinder.collarMap_zero Sanity.twoPoints.toMfd true false
    have := hout (Sum.inl false, halfLineZero) hδ
    change k (.inl (Cylinder.collarMap Sanity.twoPoints.toMfd true (true, Cylinder.zeroLine))) =
      .inl (Cylinder.collarMap Sanity.twoPoints.toMfd true (false, Cylinder.zeroLine)) at this
    rwa [e, e'] at this
  have hc : Continuous fun s : unitInterval => Sum.elim Prod.fst Prod.fst (k (.inl (true, s))) :=
    (continuous_fst.sumElim continuous_fst).comp
      (k.continuous.comp (continuous_inl.comp (Continuous.prodMk_right _)))
  have := PreconnectedSpace.constant inferInstance hc (x := (0 : unitInterval)) (y := 1)
  rw [h0, h1] at this
  exact absurd this (by decide)

end OrientedStratified.DisjointUnionSanity

end
