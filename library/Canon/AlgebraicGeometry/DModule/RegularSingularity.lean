import Canon.AlgebraicGeometry.DModule.DirectImage
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.Away.Basic


noncomputable section
open CategoryTheory Limits

universe u

namespace Algebra
section Curve

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

variable (k R) in
def mulDiffOp : R →ₐ[k] diffOp k R :=
  (Algebra.lmul k R).codRestrict (diffOp k R) fun a => by
    change _ ∈ diffOpAlong (AlgHom.id k R)
    refine Submodule.mem_iSup_of_mem 1 <| (mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
    rw [diffOpOrderLT_zero, Submodule.mem_bot]; ext x
    simp only [diffOpCommutator, coe_lmul_eq_mul, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mul_apply_apply, mul_left_comm, sub_self, LinearMap.zero_apply]

def derivationDiffOp (δ : Derivation k R R) : diffOp k R :=
  ⟨(δ : R →ₗ[k] R), by
    change _ ∈ diffOpAlong (AlgHom.id k R)
    refine Submodule.mem_iSup_of_mem 2 <| (mem_diffOpOrderLT_succ _ _ _).2 fun a =>
      (mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    ext x
    simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz,
      smul_eq_mul, add_sub_cancel_left, LinearMap.zero_apply]
    ring⟩

@[simp] theorem mulDiffOp_apply (a x : R) : (mulDiffOp k R a : Module.End k R) x = a * x := rfl

@[simp] theorem derivationDiffOp_apply (δ : Derivation k R R) (x : R) :
    (derivationDiffOp δ : Module.End k R) x = δ x := rfl

def logDiffOp (S : Subalgebra k R) (t : R) : Subalgebra k (diffOp k R) :=
  Algebra.adjoin k (mulDiffOp k R '' (S : Set R) ∪
    derivationDiffOp '' {δ | (∀ s ∈ S, δ s ∈ S) ∧ ∃ s ∈ S, δ t = t * s})

variable {F : Type u} [AddCommGroup F] [Module (diffOp k R) F]

abbrev functionSpan (S : Subalgebra k R) (s : Finset F) : Submodule (S.map (mulDiffOp k R)) F :=
  Submodule.span _ (s : Set F)

def IsLogLattice (S : Subalgebra k R) (t : R) (s : Finset F) : Prop :=
  ∀ Q ∈ logDiffOp S t, ∀ x ∈ functionSpan S s, Q • x ∈ functionSpan S s

variable (F) in
def HasRegularSingularities (S : Subalgebra k R) (t : R) : Prop :=
  ∀ m : F, ∃ s : Finset F, m ∈ functionSpan S s ∧ IsLogLattice S t s

variable (F) in
def IsOCoherentAway (t : R) : Prop :=
  ∃ s : Finset F, ∀ m : F, ∃ n : ℕ,
    mulDiffOp k R t ^ n • m ∈ Submodule.span (mulDiffOp k R).range (s : Set F)

variable (F) in
def IsRegularSingular (S : Subalgebra k R) (t : R) : Prop :=
  Function.Bijective (fun m : F => mulDiffOp k R t • m) ∧ IsOCoherentAway (k := k) F t ∧
    HasRegularSingularities F S t

variable (F) in
def exponents (S : Subalgebra k R) (t : R) : Set k :=
  {c | t ∈ S ∧ (∀ s ∈ S, ∀ n : ℕ, (∃ s' ∈ S, s ^ n = t * s') → ∃ s' ∈ S, s = t * s') ∧
    ∃ θ : Derivation k R R, (∀ s ∈ S, θ s ∈ S) ∧ (∃ s ∈ S, θ t = t + t ^ 2 * s) ∧
    ∃ s : Finset F, IsLogLattice S t s ∧ ∃ x ∈ functionSpan S s,
      (∀ y ∈ functionSpan S s, x ≠ mulDiffOp k R t • y) ∧ ∃ y ∈ functionSpan S s,
        derivationDiffOp θ • x - algebraMap k (diffOp k R) c • x = mulDiffOp k R t • y}

variable (F) in
def IsRegularSingularIn (Λ : Set k) (S : Subalgebra k R) (t : R) : Prop :=
  IsRegularSingular F S t ∧ exponents F S t ⊆ Λ

abbrev eulerQuotient (θ : Derivation k R R) (α : k) : Type u :=
  diffOp k R ⧸ @Submodule.span (diffOp k R) (diffOp k R) Ring.toSemiring _ Semiring.toModule
    {derivationDiffOp θ - algebraMap k (diffOp k R) α}

end Curve

section Variety

variable {k B R : Type u} [CommRing k] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]

def HasRegularSingularitiesAlong (φ : B →ₐ[k] R) (S : Subalgebra k R) (t : R)
    (F : ModuleCat.{u} (diffOp k B)) : Prop :=
  HasRegularSingularities ((ModuleCat.balancedTensor (D := diffOp k B) (E := diffOp k R)
    (diffOpAlong φ)).obj F) S t

/-- `F` is an `𝒪`-coherent `D`-module with regular singularities on the smooth affine curve
`C = Spec B`. The first two conditions say that `C` is a curve: `B` is a Dedekind domain of finite
type over `k` (a field is allowed, `C` is then a point). The last one says that `F` has regular
singularities at the points which a smooth curve `Spec S` adds to an open part `Spec R` of `C` as
zeros of a function `t`; these are the points at infinity of `C`, and points of `C` itself, where
it always holds.
See more: Bernstein, *Algebraic theory of D-modules*, §4.1, unnumbered. -/
def IsRegularSingularAtInfinity (F : ModuleCat.{u} (diffOp k B)) : Prop :=
  IsDedekindDomain B ∧ Algebra.FiniteType k B ∧ IsOCoherentAway (k := k) F (1 : B) ∧
    ∀ (R : Type u) [CommRing R] [Algebra k R] (φ : B →ₐ[k] R) (g : B),
      @IsLocalization.Away B _ g R _ φ.toRingHom.toAlgebra →
      ∀ (S : Subalgebra k R) (t : R), IsDedekindDomain S → IsUnit t →
        (∀ r : R, ∃ n : ℕ, t ^ n * r ∈ S) → HasRegularSingularitiesAlong φ S t F

/-- `F` is a holonomic `D`-module with regular singularities on the smooth affine curve
`C = Spec B` (`B` is a Dedekind domain of finite type over `k`; a field is allowed, `C` is then a
point): `F` is finitely generated over the differential operators, and on a dense open subset of
`C` it is `𝒪`-coherent with regular singularities. On a curve these two conditions make `F`
holonomic; in higher dimension they would not.
See more: Bernstein, *Algebraic theory of D-modules*, §4.1, unnumbered. -/
def IsRegularHolonomicOn (F : ModuleCat.{u} (diffOp k B)) : Prop :=
  IsDedekindDomain B ∧ Algebra.FiniteType k B ∧ Module.Finite (diffOp k B) F ∧
    ∃ g ∈ nonZeroDivisors B,
    ∀ (R : Type u) [CommRing R] [Algebra k R] (φ : B →ₐ[k] R),
      @IsLocalization.Away B _ g R _ φ.toRingHom.toAlgebra →
      IsRegularSingularAtInfinity ((ModuleCat.balancedTensor (D := diffOp k B)
        (E := diffOp k R) (diffOpAlong φ)).obj F)

def IsRegularDModule (F : ModuleCat.{u} (diffOp k B)) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] [IsDedekindDomain R] [Algebra.FiniteType k R]
    (φ : B →ₐ[k] R) (j : ℕ),
    IsRegularHolonomicOn (k := k) (((ModuleCat.balancedTensor (D := diffOp k B)
      (E := diffOp k R) (diffOpAlong φ)).leftDerived j).obj F)

def IsRegularDModuleIn (Λ : Set k) (F : ModuleCat.{u} (diffOp k B)) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] [IsDedekindDomain R] [Algebra.FiniteType k R]
    (φ : B →ₐ[k] R) (j : ℕ),
    Module.Finite (diffOp k R) (((ModuleCat.balancedTensor (D := diffOp k B)
      (E := diffOp k R) (diffOpAlong φ)).leftDerived j).obj F) ∧
    ∃ g ∈ nonZeroDivisors R, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (ψ : R →ₐ[k] R'),
      @IsLocalization.Away R _ g R' _ ψ.toRingHom.toAlgebra →
      IsOCoherentAway (k := k) ((ModuleCat.balancedTensor (D := diffOp k R)
        (E := diffOp k R') (diffOpAlong ψ)).obj (((ModuleCat.balancedTensor
          (D := diffOp k B) (E := diffOp k R) (diffOpAlong φ)).leftDerived j).obj F)) (1 : R') ∧
      ∀ (R'' : Type u) [CommRing R''] [Algebra k R''] (ψ' : R' →ₐ[k] R'') (g' : R'),
        @IsLocalization.Away R' _ g' R'' _ ψ'.toRingHom.toAlgebra →
        ∀ (S : Subalgebra k R'') (t : R''), IsDedekindDomain S → IsUnit t →
          (∀ r : R'', ∃ n : ℕ, t ^ n * r ∈ S) →
          HasRegularSingularities ((ModuleCat.balancedTensor (D := diffOp k R')
              (E := diffOp k R'') (diffOpAlong ψ')).obj ((ModuleCat.balancedTensor
                (D := diffOp k R) (E := diffOp k R') (diffOpAlong ψ)).obj
                  (((ModuleCat.balancedTensor (D := diffOp k B) (E := diffOp k R)
                    (diffOpAlong φ)).leftDerived j).obj F))) S t ∧
            exponents ((ModuleCat.balancedTensor (D := diffOp k R')
              (E := diffOp k R'') (diffOpAlong ψ')).obj ((ModuleCat.balancedTensor
                (D := diffOp k R) (E := diffOp k R') (diffOpAlong ψ)).obj
                  (((ModuleCat.balancedTensor (D := diffOp k B) (E := diffOp k R)
                    (diffOpAlong φ)).leftDerived j).obj F))) S t ⊆ Λ

end Variety
end Algebra
