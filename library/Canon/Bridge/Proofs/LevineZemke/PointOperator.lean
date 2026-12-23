/-
Dots on the components of a drawn link, acting on its Khovanov chains.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FormalChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnColour
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Dots on the components of a drawn link

Multiplication by `x` on the circle through a marked point commutes with the differential.  The
signs of the winding colour make it depend, on homology, on the component of the point alone, so
polynomials in the components act.

## Main definitions

* `Canon.LinkHomology.pointDot`: multiplication by `x` at a point;
* `Canon.LinkHomology.signedDot`: the same with the sign of the winding colour;
* `Canon.LinkHomology.componentAction`: the action of polynomials in the components;
* `Canon.LinkHomology.EqOnHomology`: maps of chains that agree on homology.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology

open UnorientedVirtualTangleDiagram

/-- Khovanov's chains of a diagram. -/
abbrev Chains (R : Type*) (D : LinkDiagram) : Type _ :=
  KhovanovGenerator D.toUnorientedDiagram → R

variable (R : Type*) [CommRing R]

/-- Two maps of chains agree on the classes of cycles. -/
def EqOnHomology {D D' : LinkDiagram} (f g : Chains R D →ₗ[R] Chains R D') : Prop :=
  ∀ z, khovanovDifferential R D z = 0 →
    f z - g z ∈ LinearMap.range (khovanovDifferential R D')

open scoped Classical in
/-- Multiplication by `x` on the circle through a marked point. -/
def pointDot (D : LinkDiagram) (p : MarkedPoint D.toUnorientedDiagram) :
    Module.End R (Chains R D) :=
  LinearMap.pi fun g => if g.label (markedCircle p g.state) = .x then
    LinearMap.proj (R := R) (φ := fun _ : KhovanovGenerator D.toUnorientedDiagram => R)
      ⟨g.state, Function.update g.label (markedCircle p g.state) .one⟩ else 0

/-- The coefficient of a dot at a labelled state: it moves a `1` on the circle of the point to `x`.
-/
theorem pointDot_apply (D : LinkDiagram) (p : MarkedPoint D.toUnorientedDiagram) (v : Chains R D)
    (B : Finset (Fin D.numCrossings)) (y : D.Circle B → KhovanovLabel) :
    pointDot R D p v ⟨B, y⟩ =
      if y (markedCircle p B) = .x then v ⟨B, Function.update y (markedCircle p B) .one⟩
      else 0 := by
  classical
  rw [pointDot, LinearMap.pi_apply]
  split_ifs <;> simp

/-- Two dots commute. -/
theorem pointDot_comm (D : LinkDiagram) (p q : MarkedPoint D.toUnorientedDiagram) :
    pointDot R D p * pointDot R D q = pointDot R D q * pointDot R D p := by
  refine LinearMap.ext fun v => funext fun ⟨B, y⟩ => ?_
  simp only [Module.End.mul_apply, pointDot_apply]
  by_cases h : markedCircle p B = markedCircle q B
  · simp [h]
  by_cases hp : y (markedCircle p B) = .x <;> by_cases hq : y (markedCircle q B) = .x <;>
    simp [hp, hq, Function.update_of_ne (Ne.symm h), Function.update_of_ne h,
      Function.update_comm h]

/-- The dot at a point with the sign of the winding colour there. -/
def signedDot (X : DrawnDiagram) (p : MarkedPoint X.diagram.toUnorientedDiagram) :
    Module.End R (Chains R X.diagram) :=
  (if windingColour X p then -1 else 1 : ℤ) • pointDot R X.diagram p

/-- Two signed dots commute. -/
theorem signedDot_comm (X : DrawnDiagram) (p q : MarkedPoint X.diagram.toUnorientedDiagram) :
    signedDot R X p * signedDot R X q = signedDot R X q * signedDot R X p := by
  simp only [signedDot, smul_mul_assoc, mul_smul_comm, pointDot_comm R X.diagram p q]
  exact smul_comm _ _ _

/-- The component of the link on which a marked point is drawn. -/
def pointComponent (X : DrawnDiagram) :
    MarkedPoint X.diagram.toUnorientedDiagram → Fin X.link.numComponents :=
  Sum.elim (fun x => (X.drawing.strand (x.1, LinkDiagram.isUpper x)).1)
    fun k => (X.drawing.freeCircle k).1

/-- Every component has a marked point. -/
theorem pointComponent_surjective (X : DrawnDiagram) : Function.Surjective (pointComponent X) :=
  fun i => by
  by_cases h : ∀ x, (X.drawing.strand x).1 ≠ i
  · exact ⟨.inr (X.drawing.freeCircle.symm ⟨i, h⟩), by simp [pointComponent]⟩
  · push Not at h
    obtain ⟨⟨c, b⟩, hx⟩ := h
    refine ⟨.inl (c, X.diagram.outSlot c b), ?_⟩
    show (X.drawing.strand (c, LinkDiagram.isUpper (c, X.diagram.outSlot c b))).1 = i
    rw [LinkDiagram.isUpper_outSlot]
    exact hx

/-- A marked point chosen on each component. -/
def componentPoint (X : DrawnDiagram) (i : Fin X.link.numComponents) :
    MarkedPoint X.diagram.toUnorientedDiagram :=
  (pointComponent_surjective X i).choose

/-- The chosen point of a component lies on that component. -/
theorem pointComponent_componentPoint (X : DrawnDiagram) (i : Fin X.link.numComponents) :
    pointComponent X (componentPoint X i) = i :=
  (pointComponent_surjective X i).choose_spec

/-- The action of polynomials in the components by the signed dots on them. -/
def componentAction (X : DrawnDiagram) :
    MvPolynomial (Fin X.link.numComponents) ℤ →ₐ[ℤ] Module.End R (Chains R X.diagram) :=
  letI s : Set (Module.End R (Chains R X.diagram)) :=
    Set.range fun i => signedDot R X (componentPoint X i)
  letI : CommSemiring (Algebra.adjoin ℤ s) :=
    { (Algebra.adjoin ℤ s).toSemiring with
      mul_comm := (Algebra.isMulCommutative_adjoin ℤ (s := s) (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        exact signedDot_comm R X _ _)).is_comm.comm }
  (Algebra.adjoin ℤ s).val.comp
    (aeval fun i => ⟨signedDot R X (componentPoint X i), Algebra.subset_adjoin ⟨i, rfl⟩⟩)

/-- The variable of a component acts by the signed dot at its chosen point. -/
theorem componentAction_X (X : DrawnDiagram) (i : Fin X.link.numComponents) :
    componentAction R X (MvPolynomial.X i) = signedDot R X (componentPoint X i) := by
  simp [componentAction]

end Canon.LinkHomology

end
