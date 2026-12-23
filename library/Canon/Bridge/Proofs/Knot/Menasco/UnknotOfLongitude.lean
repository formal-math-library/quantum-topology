/-
A knot with a diagram in which the longitude is a power of the meridian is an unknot.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.ReidemeisterOfProjections
import Canon.Lemmas.KhovanovRozansky.UnknotDiagram
import Canon.Lemmas.Knot.TrivialLink
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandBoundary
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.InjectiveTorus
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SeifertTube
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.UpperProduct
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Longitude
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy

/-!
# Unknots recognised by the longitude of a diagram

If the product of the upper arcs passed along a knot diagram is a power of the meridian it starts
from, the preferred longitude is trivial, as its exponent sum is zero, so it is null-homotopic in
the exterior and the knot is an unknot by the loop theorem.

## Main results

* `Diagram.PD.IsDiagramOf.unorientedEquivalent_trivialLink_of_numCrossings_eq_zero`: a knot
  with a code without crossings is trivial;
* `Diagram.PD.IsDiagramOf.unorientedEquivalent_trivialLink_of_upperProduct_mem_zpowers`: a knot
  whose code has a longitude among the powers of the meridian is trivial.
-/

noncomputable section

open Set Topology Function
open scoped Manifold

namespace Diagram.PD.IsDiagramOf

open Canon

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : PD} {o : P.Orientation}

/-- A knot with a code without crossings is trivial. -/
theorem unorientedEquivalent_trivialLink_of_numCrossings_eq_zero (hD : P.IsDiagramOf o L)
    (h0 : P.numCrossings = 0) : L.UnorientedEquivalent (Knot.trivialLink 1) := by
  obtain ⟨P₀, o₀, h₀, hP₀⟩ := KhovanovRozansky.exists_isDiagramOf_unknot
  have hl : P.loops = P₀.loops := by
    rw [KhovanovRozansky.loops_eq_of_isDiagramOf_of_numCrossings_eq_zero hD h0,
      KhovanovRozansky.loops_eq_of_isDiagramOf_of_numCrossings_eq_zero h₀ hP₀]
  have h : P₀.IsDiagramOf o₀ L := hD.of_isoCarrying ⟨hl, (finCongr h0).trans (finCongr hP₀.symm),
    fun _ => 0, fun c => absurd c.2 (by omega), fun c => absurd c.2 (by omega),
    fun c => absurd c.2 (by omega)⟩
  exact ((Knot.Link.equivalent_iff_isotopic_of_one.2
    ((Knot.Link.equivalent_iff_isotopic_of_one.1 (h.equivalent h₀)).trans
      Knot.trivialLink_one_isotopic_unknot.symm))).unorientedEquivalent

/-- **A knot whose longitude is a power of its meridian is trivial**, read on a code: here the
longitude is the product of the upper arcs passed along the knot from a visit, and the meridian is
the generator that leaves the visit. -/
theorem unorientedEquivalent_trivialLink_of_upperProduct_mem_zpowers (hD : P.IsDiagramOf o L)
    (v : Fin (P.toLinkDiagram o).numCrossings × Bool)
    (hU : (P.toLinkDiagram o).upperProduct (P.toLinkDiagram o).arcGen v
        (minimalPeriod (P.toLinkDiagram o).nextVisit v) ∈
      Subgroup.zpowers ((P.toLinkDiagram o).arcGen
        (v.1, (P.toLinkDiagram o).outSlot v.1 v.2))) :
    L.UnorientedEquivalent (Knot.trivialLink 1) := by
  classical
  obtain ⟨M, hiso, hproj⟩ := PD.isDiagramOf_iff_represents.1 hD
  revert v hproj
  generalize P.toLinkDiagram o = D
  intro v hU hproj
  obtain ⟨V⟩ := hproj.nonempty_visits
  have hM : M.IsKnot := by
    obtain ⟨e, -⟩ := hiso
    show M.numComponents = 1
    have h := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact h.symm
  set N := minimalPeriod D.nextVisit v
  let w : ℕ → Fin D.numCrossings × Bool := fun j => D.nextVisit^[j] v
  have hstep : ∀ j < N, D.edge ((w j).1, D.outSlot (w j).1 (w j).2) =
      ((w (j + 1)).1, D.inSlot (w (j + 1)).1 (w (j + 1)).2) := fun j _ => by
    simp only [w, iterate_succ_apply']
    exact (D.inSlot_visitOfSlot (x := D.edge ((w j).1, D.outSlot (w j).1 (w j).2))
      (by rw [Canon.LinkDiagram.isOutgoing_edge, Canon.LinkDiagram.isOutgoing_outSlot]; rfl)).symm
  obtain ⟨τ, hτ, -, -, hcore, e, hem, hel⟩ := V.exists_seifertTube hM w
    (D.minimalPeriod_nextVisit_pos v) hstep iterate_minimalPeriod
    (fun j hj hjN h => not_isPeriodicPt_of_pos_of_lt_minimalPeriod hj.ne' hjN h)
  set x₀ := D.arcGen (v.1, D.outSlot v.1 v.2)
  have hprod : ∀ j, ((List.range j).map fun i => D.arcGen ((w (i + 1)).1, 1) ^
      D.longitudeExponent (w (i + 1))).reverse.prod = D.upperProduct D.arcGen v j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [LinkDiagram.upperProduct_succ, ← ih]; simp [List.range_succ, w]
  -- the exponent sum of the product
  obtain ⟨k, hk⟩ := hU
  have hone : D.IsWirtingerLabelling fun _ => Multiplicative.ofAdd (1 : ℤ) :=
    ⟨fun _ => rfl, fun _ => rfl, fun c => by cases D.isPositive c <;> simp⟩
  let deg := hone.hom fun _ => Multiplicative.ofAdd 1
  have hdeg : ∀ j, deg (D.upperProduct D.arcGen v j) =
      Multiplicative.ofAdd (∑ i ∈ Finset.range j, D.longitudeExponent (w (i + 1))) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [LinkDiagram.upperProduct_succ, map_mul, map_zpow, ih, hone.hom_arcGen, Finset.sum_range_succ,
        ofAdd_add, mul_comm, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hsum : k = ∑ i ∈ Finset.range N, D.longitudeExponent (w (i + 1)) := by
    have h := (congrArg deg hk).trans (hdeg N)
    rw [map_zpow, hone.hom_arcGen, ← ofAdd_zsmul, smul_eq_mul, mul_one] at h
    exact Multiplicative.ofAdd.injective h
  have hlong : hτ.longitudeClass = 1 := by
    refine e.injective ?_
    rw [hel, map_one, hprod, ← hk]
    show x₀ ^ (-∑ i ∈ Finset.range N, D.longitudeExponent (w (i + 1))) * x₀ ^ k = 1
    rw [← zpow_add, ← hsum, neg_add_cancel, zpow_zero]
  -- the longitude in the exterior
  let ℓ : C(_root_.Circle, Torus) := ⟨fun z => (z, 1), by fun_prop⟩
  have hℓ : ¬ ℓ.Nullhomotopic := fun h => not_nullhomotopic_torusCurve (p := 0) one_ne_zero (by
    convert h using 1
    ext z <;> simp [torusCurve, ℓ])
  let c : C(_root_.Circle, knotExterior τ) :=
    (⟨_, hτ.continuous_boundaryTorus⟩ : C(Torus, knotExterior τ)).comp ℓ
  have hc : curveClass c = 1 := by
    refine (hτ.bijective_map_knotExteriorToCompl (c 1)).1 ?_
    exact hlong.trans (map_one (FundamentalGroup.map (knotExteriorToCompl τ) (c 1))).symm
  have hu := hτ.isUnknotInSphere_of_nullhomotopic Smoothing.handleStraightens hℓ c (fun z => rfl)
    (nullhomotopic_of_curveClass_eq_one c hc)
  rw [hcore] at hu
  have hL : IsUnknotInSphere L.toSphere.carrier := by
    rw [← Knot.Link.sphereImage_toPeriodOne]
    exact hu.trans hiso.areAmbientIsotopic_sphereImage.symm
  exact (Knot.Link.equivalent_iff_isotopic_of_one.2 ((Knot.Link.isotopic_of_isotopic_toSphere
    (Knot.Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.2 hL)).trans
      Knot.trivialLink_one_isotopic_unknot.symm)).unorientedEquivalent

end Diagram.PD.IsDiagramOf

end
