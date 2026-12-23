import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Change
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame

/-!
# The frame of commuting derivations dual to a basis of the differentials

Over a field of characteristic zero, if an algebra has coordinates and a basis of its differentials
whose dual derivations commute, then these derivations give a differential frame of its ring of
differential operators. On a commutative group scheme this is the frame of invariant derivations.

## Main results

* `DerivedGeometry.CoordinateSystem.frameOfBasis`: the frame.
-/

noncomputable section

namespace DerivedGeometry

namespace CoordinateSystem

open KaehlerDifferential

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] {n : ℕ}
  (c : CoordinateSystem k A (Fin n)) (w : Module.Basis (Fin n) A Ω[A⁄k])
  (d : Fin n → Derivation k A A) (hw : ∀ i f, w.repr (D k A f) i = d i f)

/-- The values of the derivations on the coordinates. -/
def transition : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => d i (c.coord j)

omit [CharZero k] in
include hw in
/-- The transition matrix is that of a change of basis, so invertible. -/
theorem isUnit_transition : IsUnit (c.transition d) := by
  have e : c.transition d = w.toMatrix c.basis := by
    ext i j
    rw [Module.Basis.toMatrix_apply, c.basis_apply, hw]
    rfl
  exact e ▸ ⟨⟨_, _, w.toMatrix_mul_toMatrix_flip c.basis, c.basis.toMatrix_mul_toMatrix_flip w⟩,
    rfl⟩

/-- The new lifts are the given derivations. -/
theorem coe_changeOp_transition (i : Fin n) :
    (c.differentialFrame.changeOp (c.transition d) i : Module.End k A) = (d i : A →ₗ[k] A) := by
  refine LinearMap.ext fun f => ?_
  conv_rhs => rw [c.derivation_eq_sum (d i)]
  simp only [DifferentialFrame.changeOp, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
    LinearMap.sum_apply]
  change _ = Derivation.coeFnAddMonoidHom (∑ j, d i (c.coord j) • c.deriv j) f
  simp only [map_sum, Finset.sum_apply]
  rfl

/-- The frame of differential operators of commuting derivations dual to a basis of the
differentials. -/
def frameOfBasis (hd : ∀ i j f, d i (d j f) = d j (d i f)) :
    DifferentialFrame A (differentialOperators k A) n :=
  c.differentialFrame.change (c.transition d)
    (fun i j => Subtype.ext <| by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_changeOp_transition,
        coe_changeOp_transition]
      exact LinearMap.ext fun f => hd i j f)
    (c.isUnit_transition w d hw)

/-- The lifts of the frame are the derivations. -/
theorem coe_frameOfBasis_op (hd : ∀ i j f, d i (d j f) = d j (d i f)) (i : Fin n) :
    ((c.frameOfBasis w d hw hd).op i : Module.End k A) = (d i : A →ₗ[k] A) :=
  c.coe_changeOp_transition d i

end CoordinateSystem

end DerivedGeometry

end
