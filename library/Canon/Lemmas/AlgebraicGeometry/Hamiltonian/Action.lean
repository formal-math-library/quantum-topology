/-
Hamiltonian actions as comodule algebras and on tensor products.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Canon.Lemmas.InvariantTheory.Comodule.TensorPoisson
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hamiltonian actions on products

A Hamiltonian action gives a comodule algebra whose points act by `HamiltonianAction.act`; for a
smooth group the conditions at the points are the conditions on the coaction.  The trivial
action with zero comoment map is Hamiltonian, and two Hamiltonian actions of one group give the
diagonal one on the tensor product, with the sum of the comoment maps.

## Main definitions

* `HamiltonianAction.trivial`: the trivial action.
* `HamiltonianAction.tensor`: the diagonal action on a tensor product.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule

namespace HamiltonianAction

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} {G H : ComplexAlgebraicGroup}

/-- The coaction of a Hamiltonian action makes a comodule algebra. -/
theorem isAlgebraCoaction (a : HamiltonianAction P G) : a.coaction.IsAlgebraCoaction :=
  ⟨a.coact_one, a.coact_mul⟩

/-- A point acts by the contraction of the coaction. -/
theorem act_eq_reynolds (a : HamiltonianAction P G) (g : G.Point) (x : A) :
    a.act g x = a.coaction.reynolds g.toLinearMap x :=
  a.act_apply g x

/-- A point derivation is a point derivation in the sense of comodule algebras. -/
theorem isPointDerivation_toForm (ξ : G.LieAlg) :
    IsPointDerivation (PointDerivation.toForm ℂ G.functions ξ) :=
  PointDerivation.toForm_mul ξ

/-- The comoment map generates the infinitesimal action of the coaction. -/
theorem bracket_comoment_eq_infinitesimal (a : HamiltonianAction P G) (ξ : G.LieAlg) (x : A) :
    P.bracket (a.comoment ξ) x =
      a.coaction.infinitesimal (PointDerivation.toForm ℂ G.functions ξ) x :=
  a.bracket_comoment ξ x

/-- The points act by Poisson automorphisms. -/
theorem act_bracket_apply (a : HamiltonianAction P G) (g : G.Point) (x y : A) :
    a.act g (P.bracket x y) = P.bracket (a.act g x) (a.act g y) := by
  simpa only [act_apply] using a.act_bracket g x y

/-- A point moves the comoment map by the adjoint action. -/
theorem act_comoment_adjoint (a : HamiltonianAction P G) (g : G.Point) (ξ : G.LieAlg) :
    a.act g (a.comoment ξ) = a.comoment (PointDerivation.adjoint g ξ) := by
  simpa only [act_apply] using a.comoment_adjoint g ξ

/-- Two actions of smooth groups whose points commute have commuting coactions. -/
theorem commutes [Algebra.Smooth ℂ G.functions] [Algebra.Smooth ℂ H.functions]
    (a : HamiltonianAction P G) (b : HamiltonianAction P H)
    (h : ∀ g g' x, a.act g (b.act g' x) = b.act g' (a.act g x)) :
    a.coaction.Commutes b.coaction :=
  commutes_of_forall_point fun g g' x ↦ by simpa only [act_eq_reynolds] using h g g' x

/-- An element fixed by the points of a smooth group is invariant. -/
theorem mem_invariants [Algebra.Smooth ℂ G.functions] (a : HamiltonianAction P G) {x : A}
    (h : ∀ g, a.act g x = x) : x ∈ a.coaction.invariants :=
  mem_invariants_of_forall_point fun g ↦ by rw [← act_eq_reynolds, h]

variable (P G) in
/-- The trivial action, with zero comoment map. -/
def trivial : HamiltonianAction P G where
  coaction := trivialAlgebra ℂ G.functions A
  coact_one := isAlgebraCoaction_trivialAlgebra.coact_one
  coact_mul := isAlgebraCoaction_trivialAlgebra.coact_mul
  act_bracket g x y := by simp [formAction_apply]
  comoment := 0
  comoment_lie ξ η := by simp
  comoment_adjoint g ξ := by simp
  bracket_comoment ξ x := by
    simp [formAction_apply, PointDerivation.toForm_one]

/-- The trivial action fixes everything. -/
@[simp]
theorem trivial_act (g : G.Point) (x : A) : (trivial P G).act g x = x := by
  simp [act_apply, formAction_apply, trivial]

/-- The trivial action has zero comoment map. -/
@[simp]
theorem trivial_comoment (ξ : G.LieAlg) : (trivial P G).comoment ξ = 0 :=
  rfl

/-- The diagonal action of a group on the product of two Hamiltonian spaces. -/
def tensor (a : HamiltonianAction P G) (b : HamiltonianAction Q G) :
    HamiltonianAction (P.tensorProduct Q) G where
  coaction := a.isAlgebraCoaction.tensor b.isAlgebraCoaction
  coact_one := (a.isAlgebraCoaction.isAlgebraCoaction_tensor b.isAlgebraCoaction).coact_one
  coact_mul := (a.isAlgebraCoaction.isAlgebraCoaction_tensor b.isAlgebraCoaction).coact_mul
  act_bracket g x y := by
    have hT := a.isAlgebraCoaction.isAlgebraCoaction_tensor b.isAlgebraCoaction
    change (a.isAlgebraCoaction.tensor b.isAlgebraCoaction).reynolds g.toLinearMap _ =
      (P.tensorProduct Q).bracket
        ((a.isAlgebraCoaction.tensor b.isAlgebraCoaction).reynolds g.toLinearMap x)
        ((a.isAlgebraCoaction.tensor b.isAlgebraCoaction).reynolds g.toLinearMap y)
    simp only [← hT.point_apply, IsAlgebraCoaction.point_tensor]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul u v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul u' v' =>
        simp only [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
          map_add, Algebra.TensorProduct.map_tmul, IsAlgebraCoaction.point_apply,
          IsAlgebraCoaction.reynolds_point_mul a.isAlgebraCoaction,
          IsAlgebraCoaction.reynolds_point_mul b.isAlgebraCoaction]
        rw [← act_eq_reynolds a g (P.bracket u u'), ← act_eq_reynolds b g (Q.bracket v v'),
          act_bracket_apply, act_bracket_apply]
        simp only [act_eq_reynolds]
  comoment := (TensorProduct.mk ℂ A B).flip 1 ∘ₗ a.comoment +
    TensorProduct.mk ℂ A B 1 ∘ₗ b.comoment
  comoment_lie ξ η := by
    have hA : ∀ x, P.bracket 1 x = 0 := fun x ↦ by
      simpa using P.bracket_skew_and_leibniz.2 1 1 x
    have hA' : ∀ x, P.bracket x 1 = 0 := fun x ↦ by
      rw [P.bracket_skew_and_leibniz.1 1 x, hA, neg_zero]
    have hB : ∀ x, Q.bracket 1 x = 0 := fun x ↦ by
      simpa using Q.bracket_skew_and_leibniz.2 1 1 x
    have hB' : ∀ x, Q.bracket x 1 = 0 := fun x ↦ by
      rw [Q.bracket_skew_and_leibniz.1 1 x, hB, neg_zero]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, PoissonAlgebra.tensorProduct, map_add,
      PoissonAlgebra.tensorProductBracket_tmul, a.comoment_lie, b.comoment_lie, hA, hA', hB, hB']
    simp
  comoment_adjoint g ξ := by
    have hT := a.isAlgebraCoaction.isAlgebraCoaction_tensor b.isAlgebraCoaction
    change (a.isAlgebraCoaction.tensor b.isAlgebraCoaction).reynolds g.toLinearMap _ = _
    simp only [← hT.point_apply, IsAlgebraCoaction.point_tensor, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, map_add,
      Algebra.TensorProduct.map_tmul, map_one, IsAlgebraCoaction.point_apply]
    rw [← act_eq_reynolds a, ← act_eq_reynolds b, act_comoment_adjoint, act_comoment_adjoint]
  bracket_comoment ξ x :=
    a.isAlgebraCoaction.bracket_comoment_tensor b.isAlgebraCoaction P Q
      (isPointDerivation_toForm ξ) (a.bracket_comoment_eq_infinitesimal ξ)
      (b.bracket_comoment_eq_infinitesimal ξ) x

/-- The diagonal action of a point. -/
theorem tensor_act (a : HamiltonianAction P G) (b : HamiltonianAction Q G) (g : G.Point) :
    (a.tensor b).act g = Algebra.TensorProduct.map (a.act g) (b.act g) := by
  refine (show (a.tensor b).act g =
    (a.isAlgebraCoaction.isAlgebraCoaction_tensor b.isAlgebraCoaction).point g from rfl).trans
      ?_
  rw [IsAlgebraCoaction.point_tensor]
  rfl

/-- The comoment map of the diagonal action. -/
@[simp]
theorem tensor_comoment (a : HamiltonianAction P G) (b : HamiltonianAction Q G) (ξ : G.LieAlg) :
    (a.tensor b).comoment ξ = a.comoment ξ ⊗ₜ 1 + 1 ⊗ₜ b.comoment ξ :=
  rfl

end HamiltonianAction
