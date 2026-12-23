import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Pi
import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing.PiOneAction.Claims

namespace FunctionAlgebraAction

variable (K : Type*) [CommRing K] {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
  {B : Type*} [Monoid B] {G : Type*} [Group G]

/-- The push-forward `e_*` on `K[B]` along a monoid automorphism `e` of `B`, as a `K`-algebra
automorphism, built from `MonoidAlgebra.mapDomainAlgHom` along `e` and along its inverse. -/
noncomputable def pushAlgEquiv (e : MulAut B) : MonoidAlgebra K B ≃ₐ[K] MonoidAlgebra K B :=
  AlgEquiv.ofAlgHom (MonoidAlgebra.mapDomainAlgHom K K e.toMonoidHom)
    (MonoidAlgebra.mapDomainAlgHom K K e.symm.toMonoidHom)
    (by
      rw [← MonoidAlgebra.mapDomainAlgHom_comp]
      convert MonoidAlgebra.mapDomainAlgHom_id (R := K) (A := K) (M := B)
      ext b
      simp)
    (by
      rw [← MonoidAlgebra.mapDomainAlgHom_comp]
      convert MonoidAlgebra.mapDomainAlgHom_id (R := K) (A := K) (M := B)
      ext b
      simp)

/-- The push-forward along `e` is `MonoidAlgebra.mapDomain e`. -/
theorem pushAlgEquiv_apply (e : MulAut B) (x : MonoidAlgebra K B) :
    pushAlgEquiv K e x = MonoidAlgebra.mapDomain e x := rfl

/-- Push-forward along the identity automorphism is the identity. -/
theorem pushAlgEquiv_one (x : MonoidAlgebra K B) : pushAlgEquiv K 1 x = x := by
  rw [pushAlgEquiv_apply]
  ext b
  simp [Finsupp.mapDomain_id]

/-- Push-forward along a product of automorphisms is the composite of the push-forwards. -/
theorem pushAlgEquiv_mul (e e' : MulAut B) (x : MonoidAlgebra K B) :
    pushAlgEquiv K (e * e') x = pushAlgEquiv K e (pushAlgEquiv K e' x) := by
  simp only [pushAlgEquiv_apply]
  ext b
  simp [Finsupp.mapDomain_comp]

/-- The pointwise action on functions: a `K`-algebra automorphism `φ` of the values and a
permutation `e` of the arguments give `f ↦ φ ∘ f ∘ e⁻¹`, as a `K`-algebra automorphism of the
algebra of functions with pointwise operations. -/
def conjAlgEquiv {V R : Type*} [Semiring R] [Algebra K R] (e : V ≃ V) (φ : R ≃ₐ[K] R) :
    (V → R) ≃ₐ[K] (V → R) where
  toFun f v := φ (f (e.symm v))
  invFun f v := φ.symm (f (e v))
  left_inv f := funext fun v => by simp
  right_inv f := funext fun v => by simp
  map_mul' f f' := funext fun v => by simp
  map_add' f f' := funext fun v => by simp
  commutes' r := funext fun v => by simp

/-- The value of the pointwise action. -/
theorem conjAlgEquiv_apply {V R : Type*} [Semiring R] [Algebra K R] (e : V ≃ V)
    (φ : R ≃ₐ[K] R) (f : V → R) (v : V) : conjAlgEquiv K e φ f v = φ (f (e.symm v)) := rfl

variable (σ : ∀ i, G →* MulAut (A i)) (τ : G →* MulAut B)

/-- The permutation of `Π i, A i` by `g`, coordinate by coordinate: `v ↦ (σ i g (v i))ᵢ`. -/
def argPerm (g : G) : (∀ i, A i) ≃ (∀ i, A i) where
  toFun v i := σ i g (v i)
  invFun v i := (σ i g)⁻¹ (v i)
  left_inv v := funext fun i => by simp [MulAut.inv_apply]
  right_inv v := funext fun i => by simp [MulAut.inv_apply]

/-- The inverse of the permutation by `g` applies `(σ i g)⁻¹` in each coordinate. -/
theorem argPerm_symm_apply (g : G) (v : ∀ i, A i) :
    (argPerm σ g).symm v = fun i => (σ i g)⁻¹ (v i) := rfl

/-- The inverse permutation of a product is the composite of the inverse permutations. -/
theorem argPerm_mul_symm (g h : G) (v : ∀ i, A i) :
    (argPerm σ (g * h)).symm v = (argPerm σ h).symm ((argPerm σ g).symm v) := by
  funext i
  simp [argPerm_symm_apply, mul_inv_rev, MulAut.mul_apply]

/-- The action of `G` on the algebra of `K[B]`-valued functions on `Π i, A i`, by `K`-algebra
automorphisms: `(g · f)(v) = (τ g)_* (f (fun i => (σ i g)⁻¹ (v i)))`. -/
noncomputable def algebraAct :
    G →* (((∀ i, A i) → MonoidAlgebra K B) ≃ₐ[K] ((∀ i, A i) → MonoidAlgebra K B)) where
  toFun g := conjAlgEquiv K (argPerm σ g) (pushAlgEquiv K (τ g))
  map_one' := by
    refine AlgEquiv.ext fun f => funext fun v => ?_
    rw [conjAlgEquiv_apply, map_one, pushAlgEquiv_one]
    simp [argPerm_symm_apply]
  map_mul' g h := by
    ext f v
    simp only [AlgEquiv.mul_apply, conjAlgEquiv_apply, map_mul, argPerm_mul_symm]
    rw [pushAlgEquiv_mul]

/-- The value of the action: pull back along `(σ i g)⁻¹` on the arguments, push forward along
`τ g` on the values. -/
theorem algebraAct_apply (g : G) (f : (∀ i, A i) → MonoidAlgebra K B) (v : ∀ i, A i) :
    algebraAct K σ τ g f v = MonoidAlgebra.mapDomain (τ g) (f fun i => (σ i g)⁻¹ (v i)) := rfl

end FunctionAlgebraAction

universe u w

namespace FunctionAlgebraAction

/-- For a family `ρ` of actions of `π₁(X, x)` on the homotopy groups, the induced action on the
1-algebra `GroupoidRing.SimplyConnectedAlgebra K m X x`: the abstract action with `σ i` the
action on `π_(i+2)` and `τ` the action on `π_(m+2)`. -/
noncomputable def simplyConnectedAction (K : Type w) [CommRing K] (m : ℕ) (X : Type u)
    [TopologicalSpace X] (x : X) (ρ : ∀ n : ℕ, HomotopyGroup.PiOneAction X x (n + 1)) :
    GroupoidRing.AlgebraAction K m X x ρ where
  act := algebraAct K (fun i : Fin m => (ρ i).act) (ρ m).act
  act_apply _ _ _ := rfl

/-- The induced action on the 1-algebra exists for every family of actions on the homotopy
groups. -/
theorem algebraActionStatement : GroupoidRing.AlgebraActionStatement.{u, w} :=
  fun K _ m X _ x ρ => ⟨simplyConnectedAction K m X x ρ⟩

/-- The statement proved is the statement unfolded: for every family there is an action with
the stated formula. -/
theorem algebraActionStatement_iff : GroupoidRing.AlgebraActionStatement.{u, w} ↔
    ∀ (K : Type w) [CommRing K] (m : ℕ) (X : Type u) [TopologicalSpace X] (x : X)
      (ρ : ∀ n : ℕ, HomotopyGroup.PiOneAction X x (n + 1)),
      Nonempty (GroupoidRing.AlgebraAction K m X x ρ) := Iff.rfl

end FunctionAlgebraAction

namespace ConcatConversion

open HomotopyGroup GroupoidRing
open scoped Topology

section Conversion

variable (X : Type u) [TopologicalSpace X] (x : X)

/-- The group isomorphism from Mathlib's fundamental group to the field's, `p ↦ op p⁻¹`. -/
noncomputable def toConcat : FundamentalGroup X x ≃* FundamentalGroup.Concat X x :=
  MulEquiv.inv' _

variable {X x}

/-- The conversion is `op` after inversion. -/
theorem toConcat_apply (p : FundamentalGroup X x) :
    toConcat X x p = MulOpposite.op p⁻¹ := rfl

/-- Mathlib's class of a loop `a` goes to the field's class of the reversed loop. -/
theorem toConcat_fromPath (a : Path x x) :
    toConcat X x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) =
      FundamentalGroup.Concat.mk a.symm := rfl

/-- Mathlib's class of a loop `a` goes to the inverse of the field's class of `a`. -/
theorem toConcat_fromPath_eq_inv (a : Path x x) :
    toConcat X x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) =
      (FundamentalGroup.Concat.mk a)⁻¹ := rfl

/-- The bare `op` reverses products: an action of the field's group read through `op` alone is
a right action of Mathlib's group. -/
theorem op_mul (p q : FundamentalGroup X x) :
    (MulOpposite.op (p * q) : FundamentalGroup.Concat X x) =
      MulOpposite.op q * MulOpposite.op p := rfl

end Conversion

section Transport

variable {Y : Type u} [TopologicalSpace Y] {y : Y} {n : ℕ}

/-- The action on `π_(n+1)(Y, y)` read as an action of Mathlib's fundamental group, through the
isomorphism `p ↦ op p⁻¹`. -/
noncomputable def mathlibAct (ρ : PiOneAction Y y n) :
    FundamentalGroup Y y →* MulAut (π_ (n + 1) Y y) :=
  ρ.act.comp (toConcat Y y).toMonoidHom

/-- Mathlib's class of a loop `a` acts as the inverse of the field's class of `a`. -/
theorem mathlibAct_fromPath (ρ : PiOneAction Y y n) (a : Path y y) :
    mathlibAct ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) =
      (ρ.act (FundamentalGroup.Concat.mk a))⁻¹ := by
  change ρ.act (toConcat Y y _) = _
  rw [toConcat_fromPath_eq_inv, map_inv]

/-- The graph of the transported action: Mathlib's `[a]` moves `c` along the reversed loop. -/
theorem smulRel_mathlibAct (ρ : PiOneAction Y y n) (a : Path y y) (c : π_ (n + 1) Y y) :
    HomotopyGroup.SMulRel (FundamentalGroup.Concat.mk a.symm) c
      (mathlibAct ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) c) :=
  ρ.smulRel _ c

end Transport

section Algebra

variable {K : Type w} [CommRing K] {m : ℕ} {X : Type u} [TopologicalSpace X] {x : X}
  {ρ : ∀ n : ℕ, PiOneAction X x (n + 1)}

/-- The action on the 1-algebra read as an action of Mathlib's fundamental group, the group
that indexes `GroupoidRing.ComponentCrossedProduct`. -/
noncomputable def mathlibAlgebraAct (α : AlgebraAction K m X x ρ) :
    FundamentalGroup X x →*
      (GroupoidRing.SimplyConnectedAlgebra K m X x ≃ₐ[K]
        GroupoidRing.SimplyConnectedAlgebra K m X x) :=
  α.act.comp (toConcat X x).toMonoidHom

/-- The formula of the transported action on the 1-algebra, in terms of the transported
actions on the homotopy groups. -/
theorem mathlibAlgebraAct_apply (α : AlgebraAction K m X x ρ) (p : FundamentalGroup X x)
    (f : GroupoidRing.SimplyConnectedAlgebra K m X x) (v : ∀ i : Fin m, π_ ((i : ℕ) + 2) X x) :
    mathlibAlgebraAct α p f v = MonoidAlgebra.mapDomain (mathlibAct (ρ m) p)
      (f fun i => (mathlibAct (ρ i) p)⁻¹ (v i)) :=
  α.act_apply _ f v

/-- At the built action, Mathlib's class of a loop `a` acts on the 1-algebra as the field's
class of the reversed loop. -/
theorem mathlibAlgebraAct_fromPath (a : Path x x) :
    mathlibAlgebraAct (FunctionAlgebraAction.simplyConnectedAction K m X x ρ)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) =
      (FunctionAlgebraAction.simplyConnectedAction K m X x ρ).act
        (FundamentalGroup.Concat.mk a.symm) := rfl

end Algebra

end ConcatConversion
