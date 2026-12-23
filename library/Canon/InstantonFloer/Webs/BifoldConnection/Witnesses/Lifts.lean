/-
Values of lifts of bifold bundles to SU(2).
-/
import Canon.Lemmas.GaugeAnalysis.Marking.SignClass
import Canon.Lemmas.GaugeAnalysis.WebsProbes.SharpValues

/-!
# Values of lifts

The frames of a bundle may differ between two charts by a rotation about one axis.  Every lift to
`SU(2)` then has there the quaternion of half the angle, up to sign, so that it changes its sign
when the frames turn once around.  Over the whole of space the trivial bundle has one lift up to
isomorphism.

## Main results

* `GaugeAnalysis.Lifts.lift_mul_self_changeBundle`: the square of a lift.
* `GaugeAnalysis.Lifts.lift_changeBundle_turn`: the sign after a full turn.
* `GaugeAnalysis.Lifts.isCompatible_flatLift_univ`: the lifts over space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb InstantonWeb.FlatModel FarTopology.Excision GaugeAnalysis.WebsProbes

noncomputable section

namespace GaugeAnalysis.Lifts

variable {R : Set (Coord 3)}

/-- The quaternion of half an angle is continuous in the angle. -/
theorem continuous_turnLift : Continuous turnLift := by
  have e : turnLift = fun t => ((Real.cos (t / 2) : ℝ) : ℍ[ℝ]) + Real.sin (t / 2) • unitI := by
    funext t
    ext <;> simp [turnLift, unitI_re, unitI_imI, unitI_imJ, unitI_imK]
  have h : Continuous fun t : ℝ => t / 2 := continuous_id.div_const 2
  rw [e]
  exact (Quaternion.continuous_coe.comp (Real.continuous_cos.comp h)).add
    ((Real.continuous_sin.comp h).smul continuous_const)

/-- The angles of such quaternions add up. -/
theorem turnLift_add (s t : ℝ) : turnLift s * turnLift t = turnLift (s + t) := by
  refine (QuaternionAlgebra.mk_mul_mk ..).trans ?_
  rw [turnLift, add_div, Real.cos_add, Real.sin_add]
  ext <;> simp
  · ring
  · ring

/-- A lift of the bundle whose frames in two charts differ by the rotation by `x₀` has, up to sign,
the quaternion of half the angle. -/
theorem lift_changeBundle (L : SpinLift changeBundle R) {p q : Bool × Set (Coord 3)}
    (hp : p ∈ L.pieces) (hq : q ∈ L.pieces) (h0 : p.1 = false) (h1 : q.1 = true) {x : Coord 3}
    (hx : x ∈ p.2) (hx' : x ∈ q.2) :
    L.lift p q x x = turnLift (x 0) ∨ L.lift p q x x = -turnLift (x 0) := by
  refine CircleModel.eq_or_neg_of_lifts (h := rotation (x 0)) ?_ (liftsRotation_rotation _)
  have h := L.liftsRotation p hp q hq x hx x hx' rfl
  simpa [changeBundle, weight, h0, h1] using h

/-- The square of a lift has the whole angle. -/
theorem lift_mul_self_changeBundle (L : SpinLift changeBundle R) {p q : Bool × Set (Coord 3)}
    (hp : p ∈ L.pieces) (hq : q ∈ L.pieces) (h0 : p.1 = false) (h1 : q.1 = true) {x : Coord 3}
    (hx : x ∈ p.2) (hx' : x ∈ q.2) :
    L.lift p q x x * L.lift p q x x = ⟨Real.cos (x 0), Real.sin (x 0), 0, 0⟩ := by
  have h : turnLift (x 0) * turnLift (x 0) = ⟨Real.cos (x 0), Real.sin (x 0), 0, 0⟩ := by
    rw [turnLift_add, turnLift, add_self_div_two]
  rcases lift_changeBundle L hp hq h0 h1 hx hx' with e | e <;> rw [e]
  · exact h
  · rw [neg_mul_neg, h]

/-- **A full turn changes the sign**: along a segment on which the frames of two charts turn once
against each other a lift goes over into its opposite. -/
theorem lift_changeBundle_turn (L : SpinLift changeBundle R) {p q : Bool × Set (Coord 3)}
    (hp : p ∈ L.pieces) (hq : q ∈ L.pieces) (h0 : p.1 = false) (h1 : q.1 = true)
    (h : ∀ t, pt t 0 0 ∈ p.2 ∩ q.2) :
    L.lift p q (pt (2 * Real.pi) 0 0) (pt (2 * Real.pi) 0 0) =
      -L.lift p q (pt 0 0 0) (pt 0 0 0) := by
  have hpt : Continuous fun t : ℝ => pt t 0 0 := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k => by fin_cases k <;> simp [continuous_id', continuous_const])
  -- up to a constant sign the lift is the quaternion of half the angle
  have hval : ∀ t, L.lift p q (pt t 0 0) (pt t 0 0) * star (turnLift t) ∈ ({1, -1} : Set ℍ[ℝ]) := by
    intro t
    have hn : turnLift t * star (turnLift t) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
        (liftsRotation_rotation t).1, one_mul, Quaternion.coe_one]
    rcases lift_changeBundle L hp hq h0 h1 (h t).1 (h t).2 with e | e <;> rw [e]
    · exact Or.inl hn
    · exact Or.inr (by rw [neg_mul]; exact congrArg _ hn)
  have hc : Continuous fun t => L.lift p q (pt t 0 0) (pt t 0 0) * star (turnLift t) :=
    ((L.continuousOn_lift p hp q hq univ id ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _,
      contDiffOn_id, fun _ _ => rfl⟩).comp_continuous hpt
        fun t => ⟨⟨mem_univ _, (h t).1⟩, (h t).2⟩).mul
        continuous_turnLift.star
  have e := isPreconnected_univ.constant_of_mapsTo (Set.toFinite ({1, -1} : Set ℍ[ℝ])).isDiscrete
    hc.continuousOn (fun t _ => hval t) (mem_univ (2 * Real.pi)) (mem_univ 0)
  have e₁ : turnLift (2 * Real.pi) = -1 := by
    ext <;> simp [turnLift]
  have e₀ : turnLift 0 = 1 := by
    ext <;> simp [turnLift]
  rw [e₁, e₀] at e
  simpa [neg_eq_iff_eq_neg] using e

/-- **A lift with explicit values**: over the whole of space the quaternions of half the angle are a
lift of the bundle whose frames in two charts differ by the rotation by `x₀`. -/
def halfLift : SpinLift changeBundle (univ : Set (Coord 3)) where
  pieces := {(false, univ), (true, univ)}
  isOpen_piece := by
    rintro p (rfl | rfl) <;>
      exact ⟨isOpen_univ, fun x _ => ⟨⟨mem_univ _, isFree_empty x⟩, mem_univ _⟩⟩
  exists_piece m _ := ⟨_, Or.inl rfl, m, mem_univ _, rfl⟩
  lift p q x _ := turnLift ((weight q.1 - weight p.1) * x 0)
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_rotation _
  lift_comp p _ q _ o _ x _ y _ z _ h _ := by
    obtain rfl : x = y := h
    rw [turnLift_add]
    congr 1
    ring
  continuousOn_lift p _ q _ U ψ _ :=
    (continuous_turnLift.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).continuousOn

/-- **Space has one lift**: every lift of the trivial bundle over the whole of space is isomorphic
to the lift in one piece. -/
theorem isCompatible_flatLift_univ (L : SpinLift trivialBundle (univ : Set (Coord 3))) :
    L.IsCompatible (flatLift isOpen_univ) univ fun _ _ => 1 := by
  have : ContractibleSpace (univ : Set (Coord 3)) :=
    (starConvex_univ (0 : Coord 3)).contractibleSpace univ_nonempty
  have : LocallyPathConnectedSpace (univ : Set (Coord 3)) := isOpen_univ.locallyPathConnectedSpace
  exact Marking.isCompatible_one_iff.2 (Marking.exists_isComparison_of_simplyConnected L _
    isOpen_univ subset_rfl subset_rfl)

end GaugeAnalysis.Lifts

end
