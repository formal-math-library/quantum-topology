/-
The action of an affine group scheme on the modules over an algebra on which it acts.
-/
import Canon.Lemmas.ComplementaryLemmas.HarishChandraModules.Family
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Modules twisted by the points of a group

Let an affine group scheme `Spec A` act on an algebra `U`.  A module over `U` is twisted by a point
of the group when every element of `U` acts through its image under the point.  The twist by a
product of points is done in two steps.

## Main results

All names are in `ComplementaryLemmas.HarishChandraModules`.

* `AlgebraAction`: an algebraic action on an algebra.
* `AlgebraAction.twistHom_mul`: the twist by a product.
* `Family.twist`, `Family.twist_baseChange`: the twist of families, and its base change.
-/

noncomputable section

open CategoryTheory TensorProduct WithConv

universe u

namespace ComplementaryLemmas.HarishChandraModules

/-- An algebraic action of the affine group scheme `Spec A` on a `k`-algebra `U` by automorphisms
of algebras: a representation on `U` whose coaction `U → U ⊗ A` is a homomorphism of algebras. -/
structure AlgebraAction (k : Type*) [CommRing k] (A : Type*) [CommRing A] [HopfAlgebra k A]
    (U : Type*) [Ring U] [Algebra k U] extends RightComodule k A U where
  isAlgebraCoaction : toRightComodule.IsAlgebraCoaction

namespace AlgebraAction

variable {k : Type*} [CommRing k] {A : Type*} [CommRing A] [HopfAlgebra k A]
  {U : Type*} [Ring U] [Algebra k U] (γ : AlgebraAction k A U)

/-- The coaction as a homomorphism of algebras. -/
def coactHom : U →ₐ[k] U ⊗[k] A :=
  AlgHom.ofLinearMap γ.coact γ.isAlgebraCoaction.coact_one γ.isAlgebraCoaction.coact_mul

/-- The values of the coaction. -/
@[simp]
theorem coactHom_apply (x : U) : γ.coactHom x = γ.coact x :=
  rfl

variable {R : Type*} [CommRing R] [Algebra k R] {M : Type*} [AddCommGroup M] [Module k M]
  [Module R M] [IsScalarTower k R M]

section Eval

variable {B : Type*} [CommRing B] [Algebra k B]

/-- An action `ρ` of `U` by `R`-linear operators, evaluated on the elements of `U ⊗ B` at an
`R`-point `p` of `Spec B`: the element `x ⊗ b` acts by `p(b) ρ(x)`. -/
def eval (p : B →ₐ[k] R) (ρ : U →ₐ[k] Module.End R M) : U ⊗[k] B →ₐ[k] Module.End R M :=
  Algebra.TensorProduct.lift ρ ((IsScalarTower.toAlgHom k R (Module.End R M)).comp p)
    fun x b ↦ Algebra.commute_algebraMap_right (p b) (ρ x)

/-- The evaluation on a pure tensor. -/
@[simp]
theorem eval_tmul (p : B →ₐ[k] R) (ρ : U →ₐ[k] Module.End R M) (x : U) (b : B) :
    eval p ρ (x ⊗ₜ b) = p b • ρ x :=
  (Algebra.TensorProduct.lift_tmul _ _ _ x b).trans
    ((Algebra.commutes (p b) (ρ x)).symm.trans (Algebra.smul_def _ _).symm)

/-- The evaluation after a change of functions along a homomorphism. -/
theorem eval_lTensor {C : Type*} [CommRing C] [Algebra k C] (f : B →ₐ[k] C) (p : C →ₐ[k] R)
    (ρ : U →ₐ[k] Module.End R M) (z : U ⊗[k] B) :
    eval p ρ (f.toLinearMap.lTensor U z) = eval (p.comp f) ρ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Operators that commute with an action of `U` commute with its evaluations. -/
theorem comp_eval {N : Type*} [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    (p : B →ₐ[k] R) {ρ : U →ₐ[k] Module.End R M} {σ : U →ₐ[k] Module.End R N} {f : M →ₗ[R] N}
    (h : ∀ x, f ∘ₗ ρ x = σ x ∘ₗ f) (z : U ⊗[k] B) : f ∘ₗ eval p ρ z = eval p σ z ∘ₗ f := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y a => rw [eval_tmul, eval_tmul, LinearMap.comp_smul, LinearMap.smul_comp, h]
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

end Eval

/-- An action of `U` by `R`-linear operators, twisted by an `R`-point `p` of `Spec A`: the element
`x` acts as `p(x)` did. -/
def twistHom (p : A →ₐ[k] R) (ρ : U →ₐ[k] Module.End R M) : U →ₐ[k] Module.End R M :=
  (eval p ρ).comp γ.coactHom

/-- The twisted action through the coaction. -/
theorem twistHom_apply (p : A →ₐ[k] R) (ρ : U →ₐ[k] Module.End R M) (x : U) :
    γ.twistHom p ρ x = eval p ρ (γ.coact x) :=
  rfl

/-- The twist by the unit of the group is trivial. -/
theorem twistHom_one (ρ : U →ₐ[k] Module.End R M) :
    γ.twistHom (1 : WithConv (A →ₐ[k] R)).ofConv ρ = ρ := by
  refine AlgHom.ext fun x ↦ ?_
  have h : ∀ z : U ⊗[k] A, eval (1 : WithConv (A →ₐ[k] R)).ofConv ρ z =
      ρ (TensorProduct.rid k U (Coalgebra.counit.lTensor U z)) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      rw [eval_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, AlgHom.convOne_def]
      exact algebraMap_smul R _ _
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [twistHom_apply, h]
  exact congrArg ρ (LinearMap.congr_fun γ.coact_counit x)

/-- The twist by a product is done in two steps. -/
theorem twistHom_mul (p q : WithConv (A →ₐ[k] R)) (ρ : U →ₐ[k] Module.End R M) :
    γ.twistHom (p * q).ofConv ρ = γ.twistHom q.ofConv (γ.twistHom p.ofConv ρ) := by
  refine AlgHom.ext fun x ↦ ?_
  let pq : A ⊗[k] A →ₐ[k] R :=
    Algebra.TensorProduct.lift p.ofConv q.ofConv fun _ _ ↦ Commute.all _ _
  have h₁ : ∀ z : U ⊗[k] A, eval (p * q).ofConv ρ z = eval pq ρ (Coalgebra.comul.lTensor U z) :=
    fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x a =>
        rw [eval_tmul, LinearMap.lTensor_tmul, eval_tmul]
        congr 1
        exact AlgHom.convMul_apply p q a
      | add x y hx hy => simp only [map_add, hx, hy]
  have h₂ : ∀ z : U ⊗[k] A, eval q.ofConv (γ.twistHom p.ofConv ρ) z =
      eval pq ρ (TensorProduct.assoc k U A A (γ.coact.rTensor A z)) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      rw [eval_tmul, LinearMap.rTensor_tmul, twistHom_apply]
      induction γ.coact x using TensorProduct.induction_on with
      | zero => simp
      | tmul y b => simp [pq, smul_smul, mul_comm]
      | add x y hx hy => rw [map_add, smul_add, hx, hy, add_tmul, map_add, map_add]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [twistHom_apply, twistHom_apply, h₁, h₂]
  exact congrArg (eval pq ρ) (LinearMap.congr_fun γ.coassoc x).symm

/-- Operators that commute with an action of `U` commute with the twisted one. -/
theorem comp_twistHom {N : Type*} [AddCommGroup N] [Module k N] [Module R N]
    [IsScalarTower k R N]
    (p : A →ₐ[k] R) {ρ : U →ₐ[k] Module.End R M} {σ : U →ₐ[k] Module.End R N} {f : M →ₗ[R] N}
    (h : ∀ x, f ∘ₗ ρ x = σ x ∘ₗ f) (x : U) :
    f ∘ₗ γ.twistHom p ρ x = γ.twistHom p σ x ∘ₗ f := by
  rw [twistHom_apply, twistHom_apply, comp_eval p h]

end AlgebraAction

namespace Family

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A] {U : Type u} [Ring U]
  [Algebra k U] (γ : AlgebraAction k A U) {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R']

/-- A family of modules twisted by an `R`-point of the group. -/
def twistObj (p : WithConv (A →ₐ[k] R)) (X : Family k U R) : Family k U R :=
  ⟨X.carrier, γ.twistHom p.ofConv X.act⟩

/-- The families of modules twisted by an `R`-point of the group. -/
def twist (p : WithConv (A →ₐ[k] R)) : Family k U R ⥤ Family k U R where
  obj := twistObj γ p
  map {X Y} φ := ⟨Hom.lin (X := X) (Y := Y) φ, γ.comp_twistHom (M := R ⊗[k] X.carrier)
    (N := R ⊗[k] Y.carrier) p.ofConv φ.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The linear map of a twisted morphism. -/
@[simp]
theorem lin_twist_map (p : WithConv (A →ₐ[k] R)) {X Y : Family k U R} (φ : X ⟶ Y) :
    Hom.lin ((twist γ p).map φ) = Hom.lin φ :=
  rfl

/-- The twist by the unit is the identity. -/
theorem twist_one : twist γ (1 : WithConv (A →ₐ[k] R)) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun X ↦ congrArg (Family.mk X.carrier) (γ.twistHom_one X.act))
    fun X Y φ ↦ eq_eqToHom_comp (V := X.carrier) (W := Y.carrier) _ _ ((twist γ 1).map φ) φ rfl

/-- The twist by a product is done in two steps. -/
theorem twist_mul (p q : WithConv (A →ₐ[k] R)) : twist γ (p * q) = twist γ p ⋙ twist γ q :=
  CategoryTheory.Functor.ext (fun X ↦ congrArg (Family.mk X.carrier) (γ.twistHom_mul p q X.act))
    fun X Y φ ↦ eq_eqToHom_comp (V := X.carrier) (W := Y.carrier) _ _ ((twist γ (p * q)).map φ)
      ((twist γ p ⋙ twist γ q).map φ)
      ((lin_twist_map γ (p * q) φ).trans
        ((lin_twist_map γ q ((twist γ p).map φ)).trans (lin_twist_map γ p φ)).symm)

/-- The base change of an evaluation. -/
theorem pushEnd_eval {B : Type*} [CommRing B] [Algebra k B] (p : B →ₐ[k] R) (f : R →ₐ[k] R')
    {V : Type u} [AddCommGroup V] [Module k V] (a : U →ₐ[k] Module.End R (R ⊗[k] V))
    (z : U ⊗[k] B) : pushEnd f V (AlgebraAction.eval p a z) =
      AlgebraAction.eval (f.comp p) ((pushEnd f V).comp a) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul y b =>
    rw [AlgebraAction.eval_tmul, AlgebraAction.eval_tmul]
    exact push_smul f (p b) (a y)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The base change of a twisted action. -/
theorem pushEnd_twistHom (p : A →ₐ[k] R) (f : R →ₐ[k] R') {V : Type u} [AddCommGroup V]
    [Module k V] (a : U →ₐ[k] Module.End R (R ⊗[k] V)) :
    (pushEnd f V).comp (γ.twistHom p a) = γ.twistHom (f.comp p) ((pushEnd f V).comp a) :=
  AlgHom.ext fun x ↦ pushEnd_eval p f a (γ.coact x)

/-- A twisted family after base change. -/
theorem baseChange_obj_twistObj (p : WithConv (A →ₐ[k] R)) (f : R →ₐ[k] R') (X : Family k U R) :
    (baseChange f).obj (twistObj γ p X) =
      twistObj γ (toConv (f.comp p.ofConv)) ((baseChange f).obj X) :=
  congrArg (fun a ↦ (⟨X.carrier, a⟩ : Family k U R'))
    (pushEnd_twistHom γ p.ofConv f (V := X.carrier) X.act)

/-- The twist is compatible with base change: a point `p` over `R` twists the families over `R'`
through its composite with `R → R'`. -/
theorem twist_baseChange (p : WithConv (A →ₐ[k] R)) (f : R →ₐ[k] R') :
    twist γ p ⋙ baseChange f = baseChange f ⋙ twist γ (toConv (f.comp p.ofConv)) :=
  CategoryTheory.Functor.ext (baseChange_obj_twistObj γ p f) fun X Y φ ↦
    eq_eqToHom_comp (V := X.carrier) (W := Y.carrier) (baseChange_obj_twistObj γ p f X)
      (baseChange_obj_twistObj γ p f Y).symm ((twist γ p ⋙ baseChange f).map φ)
      ((baseChange f ⋙ twist γ (toConv (f.comp p.ofConv))).map φ)
      ((lin_baseChange_map f ((twist γ p).map φ)).trans
        ((congrArg (push f) (lin_twist_map γ p φ)).trans
          ((lin_twist_map γ (toConv (f.comp p.ofConv)) ((baseChange f).map φ)).trans
            (lin_baseChange_map f φ)).symm))

end Family

end ComplementaryLemmas.HarishChandraModules
