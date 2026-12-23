/-
The colour on the left in a frame, read at the darts and loops of the code.
-/
import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeSmoothing
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Canon.Topology.FibersOverCircle

/-!
# The left colour at darts and loops

The left colour of a frame at a dart is the parity on the left of the strand a short way from the
crossing along the dart, and at a loop that of any point of its component.  The winding number of
the direction of a loop in the punctured plane is the growth of its logarithm.

## Main results

* `Export.leftColour_dart_eq`, `Export.leftColour_loop_eq`;
* `Export.hasLogShift_windingNumber`.
-/

noncomputable section

open Set Filter Sum Real
open scoped Topology

namespace Export

variable {X : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)

/-- The left colour at a dart is the parity on the left just after the crossing along an outgoing
dart, and just before it along an incoming one. -/
theorem leftColour_dart_eq (d : X.1.Dart) {v : Bool}
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), F.link.toPeriodOne.leftOdd (F.comp d)
      (if X.2.out d then F.par d / (2 * π) + a else F.par d / (2 * π) - a) = v) :
    F.leftColour ((X.1.codeDartPoint X.2).symm (inl d)) = v := by
  obtain ⟨x, rfl⟩ := (X.1.slotDart X.2).surjective d
  have hx : (X.1.codeDartPoint X.2).symm (inl (X.1.slotDart X.2 x)) = inl x :=
    congrArg inl ((X.1.slotDart X.2).symm_apply_apply x)
  rw [hx]
  have hup : Canon.LinkDiagram.isUpper (D := X.1.toLinkDiagram X.2) x = X.1.isOver (X.1.slotDart X.2 x) := by
    rw [Diagram.PD.isOver_slotDart]
    obtain ⟨c, s⟩ := x
    fin_cases s <;> rfl
  have hout : (X.1.toLinkDiagram X.2).isOutgoing x = X.2.out (X.1.slotDart X.2 x) := by
    rw [Diagram.PD.out_slotDart]
    rfl
  obtain ⟨hcomp, hpar⟩ := F.sameParam_strand (X.1.slotDart X.2 x)
  refine Eq.trans ?_ (Canon.Link.endColour_eq h)
  show F.link.toPeriodOne.endColour _ = _
  refine congrArg F.link.toPeriodOne.endColour (Prod.ext ?_ hout)
  show F.link.toPeriodOne.curve (F.toDrawing.strand (x.1, Canon.LinkDiagram.isUpper (D := X.1.toLinkDiagram X.2) x)).1
    (F.toDrawing.strand (x.1, Canon.LinkDiagram.isUpper (D := X.1.toLinkDiagram X.2) x)).2 = _
  rw [hup]
  obtain ⟨k, hk⟩ := hpar
  refine Eq.trans ?_ (congrArg (F.link.toPeriodOne.curve _) (show
    (F.toDrawing.strand (x.1, X.1.isOver (X.1.slotDart X.2 x))).2 + ((-k : ℤ) : ℝ) =
      F.par (X.1.slotDart X.2 x) / (2 * π) from ?_))
  · exact (congrArg (fun i => F.link.toPeriodOne.curve i _) hcomp).trans
      (F.link.toPeriodOne.curve_add_int (F.comp (X.1.slotDart X.2 x)) _ (-k)).symm
  · change 2 * π * (F.toDrawing.strand (x.1, X.1.isOver (X.1.slotDart X.2 x))).2 - _ = _ at hk
    push_cast
    rw [eq_div_iff (by positivity)]
    linear_combination hk

/-- The left colour at a loop is the parity on the left anywhere on its component. -/
theorem leftColour_loop_eq (j : Fin X.1.loops) (t : ℝ) :
    F.leftColour ((X.1.codeDartPoint X.2).symm (inr j)) =
      F.link.toPeriodOne.leftOdd (F.loop j).1 t := by
  have hfree : ∀ u, ¬F.link.toPeriodOne.IsDoublePoint ((F.toDrawing.freeCircle j).1, u) :=
    fun u => F.toDrawing.not_isDoublePoint_free j u
  show F.link.toPeriodOne.circleColour (F.toDrawing.circleSet j) = _
  refine (Canon.Link.endColour_eq_circleColour F.toDrawing.generic hfree t true).symm.trans ?_
  exact Canon.Link.endColour_eq_leftOdd F.toDrawing.generic (hfree t) true

/-- The winding number of the direction of a loop in the punctured plane is the growth of its
logarithm. -/
theorem hasLogShift_windingNumber {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (h0 : ∀ t, f t ≠ 0) {z : Circle} (γ : Path z z)
    (hγ : ∀ t : unitInterval, (γ t : ℂ) = f t / ‖f t‖) :
    Canon.HasLogShift f (Multiplicative.toAdd
      (Circle.windingNumber z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) := by
  obtain ⟨k, hk⟩ := Canon.exists_hasLogShift hc hp h0
  obtain ⟨θ, hθ, eθ, pθ⟩ := hk
  suffices h : Multiplicative.toAdd
      (Circle.windingNumber z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = k by
    rw [h]; exact ⟨θ, hθ, eθ, pθ⟩
  let Γ : C(unitInterval, ℝ) := ⟨fun t => (θ (t : ℝ)).im, by fun_prop⟩
  have hΓ : ∀ t : unitInterval, Circle.exp (Γ t) = γ t := fun t => by
    refine Subtype.ext ?_
    rw [Circle.coe_exp, hγ, ← eθ, Complex.norm_exp, eq_div_iff (by
      exact_mod_cast (Real.exp_pos _).ne')]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    exact congrArg Complex.exp ((add_comm _ _).trans (Complex.re_add_im _))
  show round (((Circle.isCoveringMap_exp.monodromy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) (Circle.argLift z) : ℝ) -
        Complex.arg z) / (2 * π)) = k
  rw [show Circle.argLift z = (⟨Complex.arg z, Circle.exp_arg z⟩ : Circle.exp ⁻¹' {z}) from rfl,
    Circle.monodromy_exp_mk_eq γ Γ hΓ]
  have h1 : Γ 1 = Γ 0 + k * (2 * π) := by
    show (θ (1 : ℝ)).im = (θ (0 : ℝ)).im + _
    have h := pθ 0
    rw [zero_add] at h
    rw [h]
    simp
  rw [h1, show Γ 0 + k * (2 * π) + (Complex.arg z - Γ 0) - Complex.arg z = k * (2 * π) by ring,
    Circle.round_int_mul_two_pi_div]

end Export

end
