/-
Complex algebraic groups and their Hamiltonian actions on affine Poisson schemes.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.InvariantTheory.Comodule.Construction
import Canon.RingTheory.Poisson.TensorProduct
import Canon.RingTheory.Coalgebra.Comodule
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Hamiltonian actions of complex algebraic groups

A complex algebraic group is given by its commutative Hopf algebra of functions.  An action on
an affine scheme is a coaction on the coordinate ring that is an algebra map, and a Hamiltonian
action is one by Poisson automorphisms with an equivariant comoment map.

## Main definitions

* `ComplexAlgebraicGroup`: an affine algebraic group over `ℂ`.
* `HamiltonianAction P G`: a Hamiltonian action of `G` on a Poisson algebra.
* `HamiltonianAction.extendLeft`, `HamiltonianAction.extendRight`: the action on one factor of a
  product.
-/

noncomputable section

open TensorProduct HopfAlgebra

/-- An affine algebraic group over `ℂ`, given by its coordinate ring: a commutative Hopf algebra
over `ℂ` of finite type.  Its complex points are the algebra maps to `ℂ`, and its Lie algebra is
`HopfAlgebra.PointDerivation` of the coordinate ring.  The complex points form a Zariski closed
subgroup of some `GL n ℂ`, on which the elements of the coordinate ring are the regular functions
(`ComplexAlgebraicGroup.exists_isClosed`), and every Zariski closed subgroup arises in this way
(`ComplexAlgebraicGroup.isClosed_iff_exists`).

See more: standard textbooks -/
structure ComplexAlgebraicGroup where
  /-- The coordinate ring. -/
  functions : Type
  [commRing : CommRing functions]
  [hopfAlgebra : HopfAlgebra ℂ functions]
  [finiteType : Algebra.FiniteType ℂ functions]

namespace ComplexAlgebraicGroup

variable (G : ComplexAlgebraicGroup)

instance instCommRing : CommRing G.functions := G.commRing

instance instHopfAlgebra : HopfAlgebra ℂ G.functions := G.hopfAlgebra

instance instFiniteType : Algebra.FiniteType ℂ G.functions := G.finiteType

/-- The complex points. -/
abbrev Point : Type := G.functions →ₐ[ℂ] ℂ

/-- The Lie algebra. -/
abbrev LieAlg : Type := PointDerivation ℂ G.functions

end ComplexAlgebraicGroup

namespace RightComodule

variable {k C M : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommMonoid M] [Module k M]

/-- The map `m ↦ (id ⊗ φ) (coact m)` of a linear form `φ`: the action of a point when `φ` is a
character, and the infinitesimal action when it is a point derivation. -/
def formAction (P : RightComodule k C M) (φ : C →ₗ[k] k) : M →ₗ[k] M :=
  TensorProduct.rid k M ∘ₗ φ.lTensor M ∘ₗ P.coact

/-- The action of a form at an element. -/
theorem formAction_apply (P : RightComodule k C M) (φ : C →ₗ[k] k) (m : M) :
    P.formAction φ m = TensorProduct.rid k M (φ.lTensor M (P.coact m)) :=
  rfl

end RightComodule

/-- A Hamiltonian action of the complex algebraic group `G` on the affine Poisson scheme
`X = Spec A`, in terms of the coordinate ring: an algebraic action of `G` by Poisson
automorphisms, given by a coaction `A → A ⊗ ℂ[G]` that is an algebra map, and a comoment map
`φ : 𝔤 → A`, a `G`-equivariant homomorphism of Lie algebras such that the derivation
`{φ ξ, ·}` is the infinitesimal action of `ξ` for every `ξ` of `𝔤`.  On an affine variety this is an
algebraic action of the points of `G` on the points of `X` that preserves the Poisson bracket, with
an equivariant moment map `μ : X → 𝔤*`, and every such action comes from exactly one
(`HamiltonianAction.bijOn_isHamiltonian`).  The group scheme then acts in the same way: the coaction
is a map of Poisson algebras and `φ` one of comodules, and this is equivalent
(`HamiltonianAction.exists_coaction_eq_iff`).

See more: moore-tachikawa-2d-tqfts-whose p.5
Convention: a point `g` acts on functions by `(g f)(x) = f(g⁻¹ x)`, which is the coaction, so `ξ` acts by `f ↦ d/dt f(exp(-tξ) x)`, an action of the Lie algebra; invariance of the bracket and equivariance are asked at the complex points, which determine them as algebraic groups over `ℂ` are reduced. -/
structure HamiltonianAction {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A)
    (G : ComplexAlgebraicGroup) where
  /-- The coaction. -/
  coaction : RightComodule ℂ G.functions A
  /-- The coaction preserves one. -/
  coact_one : coaction.coact 1 = 1
  /-- The coaction preserves products. -/
  coact_mul : ∀ a b, coaction.coact (a * b) = coaction.coact a * coaction.coact b
  /-- The points act by Poisson automorphisms. -/
  act_bracket : ∀ (g : G.Point) (a b : A),
    coaction.formAction g.toLinearMap (P.bracket a b) =
      P.bracket (coaction.formAction g.toLinearMap a) (coaction.formAction g.toLinearMap b)
  /-- The comoment map. -/
  comoment : G.LieAlg →ₗ[ℂ] A
  /-- The comoment map is a homomorphism of Lie algebras. -/
  comoment_lie : ∀ ξ η, comoment ⁅ξ, η⁆ = P.bracket (comoment ξ) (comoment η)
  /-- The comoment map is equivariant. -/
  comoment_adjoint : ∀ (g : G.Point) (ξ : G.LieAlg),
    coaction.formAction g.toLinearMap (comoment ξ) = comoment (PointDerivation.adjoint g ξ)
  /-- The comoment map generates the infinitesimal action. -/
  bracket_comoment : ∀ (ξ : G.LieAlg) (a : A),
    P.bracket (comoment ξ) a = coaction.formAction (PointDerivation.toForm ℂ G.functions ξ) a

namespace HamiltonianAction

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G : ComplexAlgebraicGroup}

/-- The coaction as an algebra map. -/
def coactAlgHom (a : HamiltonianAction P G) : A →ₐ[ℂ] A ⊗[ℂ] G.functions :=
  AlgHom.ofLinearMap a.coaction.coact a.coact_one a.coact_mul

/-- The automorphism of the coordinate ring by which a point acts. -/
def act (a : HamiltonianAction P G) (g : G.Point) : A →ₐ[ℂ] A :=
  (Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ A) g).comp a.coactAlgHom)

/-- The action of a point through the coaction. -/
theorem act_apply (a : HamiltonianAction P G) (g : G.Point) (x : A) :
    a.act g x = a.coaction.formAction g.toLinearMap x := by
  simp only [act, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, RightComodule.formAction_apply,
    show a.coactAlgHom x = a.coaction.coact x from rfl]
  induction a.coaction.coact x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp

variable {B : Type} [CommRing B] [Algebra ℂ B] {Q : PoissonAlgebra ℂ B}

/-- A Poisson bracket with one vanishes. -/
theorem bracket_one (P : PoissonAlgebra ℂ A) (a : A) :
    P.bracket 1 a = 0 ∧ P.bracket a 1 = 0 := by
  have h : P.bracket a 1 = 0 := by simpa using P.leibniz a 1 1
  exact ⟨by rw [P.bracket_skew_and_leibniz.1, h, neg_zero], h⟩

/-- A form on the group acts on the first factor of a product with a trivial algebra. -/
theorem formAction_extendLeft (a : HamiltonianAction P G) (φ : G.functions →ₗ[ℂ] ℂ) (x : A)
    (y : B) :
    (RightComodule.IsAlgebraCoaction.tensor ⟨a.coact_one, a.coact_mul⟩
      (RightComodule.isAlgebraCoaction_trivialAlgebra
        (k := ℂ) (H := G.functions) (A := B))).formAction φ (x ⊗ₜ y) =
      a.coaction.formAction φ x ⊗ₜ y := by
  rw [RightComodule.formAction_apply, RightComodule.formAction_apply,
    RightComodule.IsAlgebraCoaction.tensor_coact_tmul]
  induction a.coaction.coact x using TensorProduct.induction_on with
  | zero => simp
  | tmul u c => simp [smul_tmul']
  | add u v hu hv => simp only [map_add, add_mul, add_tmul, hu, hv]

/-- A form on the group acts on the second factor of a product with a trivial algebra. -/
theorem formAction_extendRight (b : HamiltonianAction Q G) (φ : G.functions →ₗ[ℂ] ℂ) (x : A)
    (y : B) :
    ((RightComodule.isAlgebraCoaction_trivialAlgebra (k := ℂ) (H := G.functions) (A := A)).tensor
      ⟨b.coact_one, b.coact_mul⟩).formAction φ (x ⊗ₜ y) =
      x ⊗ₜ b.coaction.formAction φ y := by
  rw [RightComodule.formAction_apply, RightComodule.formAction_apply,
    RightComodule.IsAlgebraCoaction.tensor_coact_tmul]
  induction b.coaction.coact y using TensorProduct.induction_on with
  | zero => simp
  | tmul u c => simp
  | add u v hu hv => simp only [map_add, mul_add, tmul_add, hu, hv]

/-- A Hamiltonian action on the first factor of a product of affine Poisson schemes, the group
acting trivially on the second. -/
def extendLeft (a : HamiltonianAction P G) (Q : PoissonAlgebra ℂ B) :
    HamiltonianAction (P.tensorProduct Q) G where
  coaction := RightComodule.IsAlgebraCoaction.tensor ⟨a.coact_one, a.coact_mul⟩
    (RightComodule.isAlgebraCoaction_trivialAlgebra (k := ℂ) (H := G.functions) (A := B))
  coact_one := (RightComodule.IsAlgebraCoaction.isAlgebraCoaction_tensor
    ⟨a.coact_one, a.coact_mul⟩ RightComodule.isAlgebraCoaction_trivialAlgebra).coact_one
  coact_mul := (RightComodule.IsAlgebraCoaction.isAlgebraCoaction_tensor
    ⟨a.coact_one, a.coact_mul⟩ RightComodule.isAlgebraCoaction_trivialAlgebra).coact_mul
  act_bracket g u v := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
    | tmul x y =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | tmul z w =>
        simp only [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, map_add,
          formAction_extendLeft, a.act_bracket]
        simp only [← act_apply, map_mul]
  comoment := (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B).toLinearMap ∘ₗ a.comoment
  comoment_lie ξ η := by
    simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
      a.comoment_lie, bracket_one]
  comoment_adjoint g ξ := by
    simp [formAction_extendLeft, a.comoment_adjoint]
  bracket_comoment ξ u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul x y =>
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
        formAction_extendLeft, a.bracket_comoment, bracket_one]

/-- A Hamiltonian action on the second factor of a product of affine Poisson schemes, the group
acting trivially on the first. -/
def extendRight (P : PoissonAlgebra ℂ A) (b : HamiltonianAction Q G) :
    HamiltonianAction (P.tensorProduct Q) G where
  coaction := (RightComodule.isAlgebraCoaction_trivialAlgebra (k := ℂ) (H := G.functions)
    (A := A)).tensor ⟨b.coact_one, b.coact_mul⟩
  coact_one := (RightComodule.isAlgebraCoaction_trivialAlgebra.isAlgebraCoaction_tensor
    ⟨b.coact_one, b.coact_mul⟩).coact_one
  coact_mul := (RightComodule.isAlgebraCoaction_trivialAlgebra.isAlgebraCoaction_tensor
    ⟨b.coact_one, b.coact_mul⟩).coact_mul
  act_bracket g u v := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
    | tmul x y =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => simp only [map_add, hv, hw]
      | tmul z w =>
        simp only [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, map_add,
          formAction_extendRight, b.act_bracket]
        simp only [← act_apply, map_mul]
  comoment := (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B).toLinearMap ∘ₗ b.comoment
  comoment_lie ξ η := by
    simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
      b.comoment_lie, bracket_one]
  comoment_adjoint g ξ := by
    simp [formAction_extendRight, b.comoment_adjoint]
  bracket_comoment ξ u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | tmul x y =>
      simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
        formAction_extendRight, b.bracket_comoment, bracket_one]

/-- A point moves the first factor only. -/
theorem act_extendLeft (a : HamiltonianAction P G) (g : G.Point) (x : A) (y : B) :
    (extendLeft a Q).act g (x ⊗ₜ y) = a.act g x ⊗ₜ y := by
  rw [act_apply, act_apply]
  exact formAction_extendLeft a _ x y

/-- A point moves the second factor only. -/
theorem act_extendRight (b : HamiltonianAction Q G) (g : G.Point) (x : A) (y : B) :
    (extendRight P b).act g (x ⊗ₜ y) = x ⊗ₜ b.act g y := by
  rw [act_apply, act_apply]
  exact formAction_extendRight b _ x y

end HamiltonianAction

end
