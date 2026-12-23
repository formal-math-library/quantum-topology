/-
The flattening equation of a simple peripheral curve.
-/
import Canon.Lemmas.ComparisonTheorems.PeripheralEquation.Multicurve
import Canon.Lemmas.Checks.NormalCurve.Components
import Canon.Lemmas.SpineCalculus.NeumannZagier.EdgeRowRank
import Canon.Lemmas.ThreeDIndex.ChargeIndex

/-!
# The flattening equation of a simple peripheral curve

The signed sum of a flattening along a normal loop depends on more than the class of the loop: a
curl changes it by two.  For loops with simple curves it depends on the class alone, when that is
not zero: the corner numbers of two such curves differ by weights of the vertices and of the
triangles of the cusps that balance, and these add nothing to the sum.

## Main results

* `ComparisonTheorems.PeripheralEquation.sum_turningNumber_mul_eq`: essential multicurves of one class
  have the same signed sums.
* `ComparisonTheorems.PeripheralEquation.isCombinatorialFlattening_iff`: simple loops of one class have
  the same flattenings.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.CuspLoop

namespace ComparisonTheorems.PeripheralEquation

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- **Essential multicurves of one class have the same signed sums** of every flattening. -/
theorem sum_turningNumber_mul_eq (hT : T.IsTorusCusped) {γ γ' : T.NormalMulticurve}
    (hγ : γ.IsEssential) (hγ' : γ'.IsEssential) (hx : γ.homologyClass = γ'.homologyClass)
    {f : T.Tet → Fin 3 → ℤ} (h1 : ∀ t, ∑ j, f t j = 1)
    (h2 : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j = 2) :
    ∑ t, ∑ j, γ'.turningNumber t j * f t j = ∑ t, ∑ j, γ.turningNumber t j * f t j := by
  have hmem := QuotientAddGroup.eq.1 hx
  rw [AddSubgroup.mem_addSubgroupOf, mem_peripheralBoundaries_iff hT.1 fun t a => ?_] at hmem
  · obtain ⟨u, κ, hw, hbal⟩ := DartSurface.turn_sub_mem_balanced hT.isFlat_cuspDarts
      (hγ.isEssential_toCurves hT.1) (hγ'.isEssential_toCurves hT.1) (by
        convert hmem using 1
        funext s
        simp only [Pi.sub_apply, flux_turn_toCurves]
        simp
        ring)
    have hturn : ∀ s : T.Wedge, γ'.cornerTurning s.1 (s.2.1 0) (s.2.1 1) =
        γ.cornerTurning s.1 (s.2.1 0) (s.2.1 1) + u (T.vertexAt (Wedge.corner T s)) +
          κ (s.1, s.2.1 0) := fun s => by
      have h := hw s
      rw [Pi.sub_apply, NormalMulticurve.turn_toCurves, NormalMulticurve.turn_toCurves] at h
      rw [add_assoc]
      exact sub_eq_iff_eq_add'.1 h
    have hedge (U : T.Edge → ℤ) :
        ∑ t, ∑ j, (∑ e, U e * (T.edgeCount e t j : ℤ)) * f t j = 2 * ∑ e, U e := by
      simp_rw [sum_mul, mul_assoc]
      rw [sum_congr rfl fun t _ => sum_comm, sum_comm, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      simp_rw [← mul_sum]
      rw [h2, mul_comm]
    have htri : ∑ t, ∑ j, (∑ a, κ (t, a)) * f t j = ∑ x, κ x := by
      simp_rw [← mul_sum, h1, mul_one]
      rw [Fintype.sum_prod_type]
    have hfiber : ∑ e, ∑ v with CuspVertex.edge T v = e, u v = ∑ v, u v := sum_fiberwise _ _ _
    simp_rw [turningNumber_eq_add hT.1 γ γ' u κ hturn, add_mul, sum_add_distrib]
    rw [hedge, hfiber, htri, add_assoc, hbal, add_zero]
  · exact (-(⟨_, γ.sideFlux_mem_peripheralCycles⟩ : T.peripheralCycles) +
      ⟨_, γ'.sideFlux_mem_peripheralCycles⟩).2.1 t a

variable {L : T.CuspLoop} (C : L.SimpleCurve) (h : T.IsOrientedIdeal)

open Classical in
/-- The arcs of the multicurve of a simple curve turn against the loop: the orientation of the
loops is the opposite one. -/
theorem cornerTurning_multicurve :
    (multicurve C h).cornerTurning = -SpineCalculus.loopWeight L := by
  funext t a c
  show signedCount (stepArcs C t a c) = -SpineCalculus.loopWeight L t a c
  rw [signedCount, stepArcs, List.map_map, cornerSteps,
    ((List.mergeSort_perm _ _).map _).sum_eq, Checks.NormalCurve.sum_map_filter,
    SpineCalculus.loopWeight, ← sum_neg_distrib, Fin.sum_univ_def]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rcases Int.units_eq_one_or (Perm.sign (L.step i).2) with e | e <;> simp [e, apply_ite Neg.neg]

/-- Its turning numbers are minus the corner counts of the loop. -/
theorem turningNumber_multicurve (t : T.Tet) (j : Fin 3) :
    (multicurve C h).turningNumber t j = -L.cornerCount t j := by
  have key : ∀ j (π : Perm (Fin 4)), Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j →
      π 1 = SpineCalculus.typePartner j (π 0) := by decide +kernel
  have inj : ∀ j (π σ : Perm (Fin 4)), Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j →
      Perm.sign σ = 1 ∧ (leadingEdge σ).parameterIndex = j → π 0 = σ 0 → π = σ := by
    decide +kernel
  have surj : ∀ j a, ∃ π : Perm (Fin 4),
      (Perm.sign π = 1 ∧ (leadingEdge π).parameterIndex = j) ∧ π 0 = a := by decide +kernel
  rw [← SpineCalculus.turningRow_loopWeight, SpineCalculus.turningRow, ← sum_neg_distrib,
    NormalMulticurve.turningNumber, cornerTurning_multicurve]
  refine sum_nbij (fun π => π 0) (fun _ _ => mem_univ _)
    (fun π hπ σ hσ => inj j π σ (by simpa using hπ) (by simpa using hσ))
    (fun a _ => by simpa using surj j a) fun π hπ => ?_
  rw [← key j π (by simpa using hπ)]
  rfl

/-- Its class is that of the loop. -/
theorem homologyClass_multicurve :
    (multicurve C h).homologyClass = SpineCalculus.loopClass L := by
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  show T.sideFlux (multicurve C h).cornerTurning = SpineCalculus.loopFlux L
  rw [cornerTurning_multicurve, ← neg_neg (SpineCalculus.loopFlux L),
    ← SpineCalculus.NeumannZagier.sideFlux_loopWeight_eq_neg]
  funext t a b
  simp only [sideFlux, Pi.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- It is essential when the loop has a class. -/
theorem isEssential_multicurve (hL : SpineCalculus.loopClass L ≠ 0) :
    (multicurve C h).IsEssential := by
  obtain ⟨hb, hl⟩ := multicurve_steps C h
  have hconn : ∀ i, (multicurve C h).SameComponent (SpineCalculus.stepArc L (position C) 0)
      (SpineCalculus.stepArc L (position C) i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact .refl _
    | succ i ih =>
      refine .trans _ _ _ ih ?_
      rw [← Fin.coeSucc_eq_succ]
      exact (hl i.castSucc).2.elim (.rel _ _) fun h => .symm _ _ (.rel _ _ h)
  have hall : ∀ u : Checks.NormalCurve.Arc (multicurve C h),
      (multicurve C h).SameComponent (SpineCalculus.stepArc L (position C) 0) u.place := fun u => by
    obtain ⟨i, -, hi⟩ := hb.surjOn (a := u.place) u.2.2
    exact hi ▸ hconn i
  refine (Checks.NormalCurve.isEssential_iff_homologyClass_ne_zero h (multicurve C h)
    ⟨((L.step 0).1, (L.step 0).2 0, (L.step 0).2 1), ⟨position C 0, hb.mapsTo (Set.mem_univ 0)⟩⟩
    fun u v => .trans _ _ _ (.symm _ _ (hall u)) (hall v)).2 ?_
  rwa [homologyClass_multicurve]

/-- **Simple loops of one class have the same flattenings**, when the class is not zero. -/
theorem isCombinatorialFlattening_iff (hT : T.IsTorusCusped) {L L' : T.CuspLoop} {x x' : M}
    {γ : Path x x} {γ' : Path x' x'} (hγ : L.IsSimpleRealization γ)
    (hγ' : L'.IsSimpleRealization γ') (h : SpineCalculus.loopClass L = SpineCalculus.loopClass L')
    (h0 : SpineCalculus.loopClass L ≠ 0) (f : T.Tet → Fin 3 → ℤ) :
    T.IsCombinatorialFlattening L f ↔ T.IsCombinatorialFlattening L' f := by
  obtain ⟨C⟩ := hγ.nonempty_simpleCurve
  obtain ⟨C'⟩ := hγ'.nonempty_simpleCurve
  refine and_congr_right fun hO => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  have := sum_turningNumber_mul_eq hT (isEssential_multicurve C hO h0)
    (isEssential_multicurve C' hO (h ▸ h0))
    (by rw [homologyClass_multicurve, homologyClass_multicurve, h]) h1 h2
  simp only [turningNumber_multicurve, neg_mul, sum_neg_distrib, neg_inj] at this
  rw [this]

end ComparisonTheorems.PeripheralEquation

end
