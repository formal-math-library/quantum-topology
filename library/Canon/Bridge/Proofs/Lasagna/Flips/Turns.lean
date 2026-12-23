/-
Khovanov–Rozansky algebras have turns.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.Factorisation
import Canon.Bridge.Proofs.Lasagna.Flips.TubularDot
import Canon.Bridge.Proofs.Lasagna.Flips.TurnSteps
import Canon.Bridge.Proofs.Lasagna.Twist.Ignores
import Canon.Lasagna.SphereProduct.Proofs.DotSlide.UnknotClasses
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionDegree
import Canon.Lasagna.SphereProduct.Proofs.Shapes.SweptFields

/-!
# Turns in Khovanov–Rozansky homology

In `gl₂` Khovanov–Rozansky homology over a field of characteristic zero, turning one copy of a
component of a framed link in place and moving it to its place in the turned cable is a turn, with
the shift of the linking matrix, given the value of the standard handle.

## Main results

* `Lasagna.Theory.IsKhRTwo.hasTurns`: the turns.
-/

open scoped Manifold ContDiff DirectSum
open Metric

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

/-- **`gl₂` Khovanov–Rozansky homology has turns**, given the value of the standard handle. -/
theorem Theory.IsKhRTwo.hasTurns {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo)
    (hcap : ∃ x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1), A.IsDot x ∧
      ∀ U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot,
        U.surface.carrier = FoamCat.KirbyColour.flatHandle →
        DirectSum.of (fun q => A.space roundUnknot q)
            (U.surface.degree 2 fun e : Empty => e.elim)
            (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) =
          (2 : k) • DirectSum.of (fun q => A.space roundUnknot q) (0, ((2 : ℕ) : ℤ) - 1) x)
    {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {T : Knot.Tube L.toLink} (hT : L.IsFramedBy T)
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) :
    HasTurns A T (turnShift (L.toLink.linkingMatrix L.framing)) x := by
  obtain ⟨x₀, hx₀, hval⟩ := hcap
  obtain rfl : x = x₀ := Theory.isDot_unique hA.hasUnlinkValues hx hx₀
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  have hfac := fun l => hA.factorsThroughSymmetricGroups T l
  obtain ⟨Φ, hdeg, hsq⟩ := hA.exists_tubeFlips so T
  intro α i
  have hex : ∀ (a : Multiplicity α) (h : 1 ≤ a.1.1 i), ∃ K : SphereLink,
      Shape.IsPlaced T K (fun b : Strand a.1 => b.1) Strand.point
        fun b => (Strand.flip h b).direction := fun a h =>
    Shape.exists_isPlaced T _ _ _ (Strand.flip_dir_sq h) fun _ _ => Strand.point_injective
  choose K hK using hex
  have hmove : ∀ (a : Multiplicity α) (h : 1 ≤ a.1.1 i),
      ∃ e : (⨁ d, A.space (K a h) d) ≃ₗ[k] CableSpaces A T (flipIndex i a.1),
        A.IsMotionMap (fun b : Strand a.1 => b.1) (fun b => (Strand.flip h b).direction)
          (Strand.turnPath h) T 0 1 e.toLinearMap := fun a h =>
    (A.exists_motionEquiv (Strand.isMotion_turnPath h (Strand.flip_dir_sq h))
      (isPlaced_turnPath_zero h (hK a h)) (isPlaced_turnPath_one h)).imp fun _ he => he.1
  choose M hM using hmove
  refine ⟨fun a h => (Φ _ _ (isFlippedPair_turned h (hK a h))).trans (M a h),
    fun a h d v => ?_, fun a h j => ?_, fun a h b => ?_,
    fun a h b b' E E' hE hE' hfirst hperm => ?_⟩
  · obtain ⟨w, hw⟩ := hdeg _ _ (isFlippedPair_turned h (hK a h)) d v
    have e : flipDegree (flipNumber (cable T a.1) (K a h)) d =
        d + (turnShift (L.toLink.linkingMatrix L.framing) α i,
          -turnShift (L.toLink.linkingMatrix L.framing) α i) := by
      rw [flipNumber_turned L hT a h (hK a h), flipDegree, neg_neg]
    obtain ⟨w', hw'⟩ := Theory.IsMotionMap.exists_apply_of
      (Strand.isMotion_turnPath h (Strand.flip_dir_sq h)) (Set.left_mem_Icc.2 zero_le_one)
      (Set.right_mem_Icc.2 zero_le_one) (isPlaced_turnPath_zero h (hK a h))
      (isPlaced_turnPath_one h) (hM a h) _ w
    rw [← e]
    refine ⟨w', ?_⟩
    rw [LinearEquiv.trans_apply, hw]
    exact hw'
  · exact Theory.flip_motion_bareMap hsq
      (Theory.ignoresSweptFields_of_ignoresFraming hA.ignoresFraming T) h j (hK a h)
      (hK (a.addPair j) (le_addPair_fst h)) (hM a h) (hM (a.addPair j) (le_addPair_fst h))
  · refine Theory.flip_motion_strandDot hsq x h (hK a h) (hM a h) b ?_
    obtain ⟨C, hC⟩ := Theory.exists_tubularDot hA.ignoresFraming T (fun c : Strand a.1 => c.1)
      Strand.point (Shape.point_im a.1) norm_point_lt_one (fun _ _ => Strand.point_injective) b x
      (2 : k) hval
    refine ⟨C, fun dir J hJ => ?_⟩
    obtain ⟨I, D, E, ρ, t, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hC dir J hJ
    exact ⟨I, D, E, ρ, t, 2, h₁, h₂, h₃, h₄, h₅, h₆, h₇, two_ne_zero, h₈⟩
  · exact Theory.flip_motion_braid hsq hfac h (hK a h) (hM a h) b b' hE hE' hfirst hperm

end Lasagna

end
