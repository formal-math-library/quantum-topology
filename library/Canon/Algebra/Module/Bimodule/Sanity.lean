import Canon.Algebra.Module.Bimodule
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace BimoduleSanity

open MulOpposite

section General

variable (X Y Z : Type*) [Ring X] [Ring Y] [AddCommGroup Z]

/-- Mathlib's spelling of a bimodule, `[Module X Z] [Module Yᵐᵒᵖ Z] [SMulCommClass X Yᵐᵒᵖ Z]`,
gives a bimodule structure with these two actions. -/
def ofSMulCommClass [Module X Z] [Module Yᵐᵒᵖ Z] [SMulCommClass X Yᵐᵒᵖ Z] : Bimodule X Y Z where
  smul_assoc x y z := (smul_comm x (op y) z).symm

/-- Agreement with Mathlib: given a left `X`-module structure and a right `Y`-module structure
on `Z`, a bimodule structure with these two actions exists exactly when the actions commute. -/
theorem exists_bimodule_iff_smulCommClass (m : Module X Z) (m' : Module Yᵐᵒᵖ Z) :
    (∃ B : Bimodule X Y Z, B.module = m ∧ B.opModule = m') ↔ SMulCommClass X Yᵐᵒᵖ Z := by
  constructor
  · rintro ⟨B, rfl, rfl⟩
    refine @SMulCommClass.mk X Yᵐᵒᵖ Z B.module.toSMul B.opModule.toSMul fun x y z => ?_
    obtain ⟨y, rfl⟩ := op_surjective y
    exact (B.smul_assoc x y z).symm
  · intro h
    exact ⟨ofSMulCommClass X Y Z, rfl, rfl⟩

/-- In a bimodule every `x` acts by a homomorphism of right `Y`-modules and every `y` by a
homomorphism of left `X`-modules: the two families of endomorphisms of `Z` commute. -/
theorem commute_toAddMonoidEnd (B : Bimodule X Y Z) (x : X) (y : Y) :
    Commute (@Module.toAddMonoidEnd X Z _ _ B.module x)
      (@Module.toAddMonoidEnd Yᵐᵒᵖ Z _ _ B.opModule (op y)) := by
  refine AddMonoidHom.ext fun z => ?_
  exact (B.smul_assoc x y z).symm

end General

section RingHom

variable {X Y R : Type*} [Ring X] [Ring Y] [Ring R]

/-- For ring homomorphisms `f : X → R` and `g : Y → R`, the ring `R` is an `X`-`Y` bimodule by
`x z = f x * z` and `z y = z * g y`. -/
def ofRingHom (f : X →+* R) (g : Y →+* R) : Bimodule X Y R :=
  letI : Module X R := Module.compHom R f
  letI : Module Yᵐᵒᵖ R := Module.compHom R g.op
  { smul_assoc := fun x y z => mul_assoc (f x) z (g y) }

/-- The two actions of `ofRingHom f g` are `x z = f x * z` and `z y = z * g y`. -/
theorem ofRingHom_smul (f : X →+* R) (g : Y →+* R) (x : X) (y : Y) (z : R) :
    (ofRingHom f g).module.smul x z = f x * z ∧
      (ofRingHom f g).opModule.smul (op y) z = z * g y :=
  ⟨rfl, rfl⟩

/-- Example (the regular bimodule): every ring `R` is an `R`-`R` bimodule under left and right
multiplication; the law `(x z) y = x (z y)` is associativity. -/
theorem exists_regular_bimodule (R : Type*) [Ring R] :
    ∃ B : Bimodule R R R, (∀ x z : R, B.module.smul x z = x * z) ∧
      ∀ y z : R, B.opModule.smul (op y) z = z * y :=
  ⟨ofRingHom (RingHom.id R) (RingHom.id R), fun _ _ => rfl, fun _ _ => rfl⟩

/-- Example (a ring over a subring): for a subring `N` of `M`, the ring `M` is an `N`-`N`
bimodule under multiplication by the elements of `N` on either side. -/
theorem exists_subring_bimodule (M : Type*) [Ring M] (N : Subring M) :
    ∃ B : Bimodule N N M, (∀ (x : N) (z : M), B.module.smul x z = x * z) ∧
      ∀ (y : N) (z : M), B.opModule.smul (op y) z = z * y :=
  ⟨ofRingHom N.subtype N.subtype, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Example (induction from a subgroup): for a subgroup `H` of a group `G`, the integral group
ring `ℤ[G]` is a `ℤ[G]`-`ℤ[H]` bimodule, `ℤ[H]` acting on the right through `ℤ[H] → ℤ[G]`. -/
theorem exists_groupRing_bimodule (G : Type*) [Group G] (H : Subgroup G) :
    ∃ B : Bimodule (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ H) (MonoidAlgebra ℤ G),
      (∀ x z : MonoidAlgebra ℤ G, B.module.smul x z = x * z) ∧
        ∀ (y : MonoidAlgebra ℤ H) (z : MonoidAlgebra ℤ G),
          B.opModule.smul (op y) z = z * MonoidAlgebra.mapDomainRingHom ℤ H.subtype y :=
  ⟨ofRingHom (RingHom.id _) (MonoidAlgebra.mapDomainRingHom ℤ H.subtype),
    fun _ _ => rfl, fun _ _ => rfl⟩

end RingHom

section Commutative

/-- Example (modules over a commutative ring): a module `M` over a commutative ring `R` is an
`R`-`R` bimodule with the right action `m r = r m`. -/
theorem exists_bimodule_of_commRing (R M : Type*) [CommRing R] [AddCommGroup M] [m : Module R M] :
    ∃ B : Bimodule R R M, B.module = m ∧ ∀ (r : R) (z : M), B.opModule.smul (op r) z = r • z := by
  let _ : Module Rᵐᵒᵖ M := Module.compHom M ((RingEquiv.toOpposite R).symm : Rᵐᵒᵖ →+* R)
  exact ⟨{ smul_assoc := fun x y z => smul_comm y x z }, rfl, fun _ _ => rfl⟩

end Commutative

section NonExample

/-- The `2 × 2` integer matrices. -/
abbrev M₂ : Type := Matrix (Fin 2) (Fin 2) ℤ

/-- A right action of `M₂` on itself: `z y = yᵀ * z`. It is a right action because transposition
reverses products. -/
@[instance_reducible]
def transposeModule : Module M₂ᵐᵒᵖ M₂ :=
  Module.compHom M₂ ((Matrix.transposeRingEquiv (Fin 2) ℤ).symm : M₂ᵐᵒᵖ →+* M₂)

/-- The action of `transposeModule` is `z y = yᵀ * z`. -/
theorem transposeModule_smul (y z : M₂) : transposeModule.smul (op y) z = y.transpose * z :=
  rfl

/-- Non-example: left multiplication `x z = x * z` and the right action `z y = yᵀ * z` of the
`2 × 2` integer matrices on themselves are both module structures, and they do not commute, so
no bimodule structure has these two actions. -/
theorem not_exists_bimodule_transpose :
    ¬ ∃ B : Bimodule M₂ M₂ M₂, B.module = Semiring.toModule ∧ B.opModule = transposeModule := by
  rintro ⟨B, h₁, h₂⟩
  have h := B.smul_assoc !![0, 1; 0, 0] !![0, 1; 0, 0] 1
  have e₁ : ∀ x z : M₂, B.module.smul x z = x * z := by rw [h₁]; intro x z; rfl
  have e₂ : ∀ y z : M₂, B.opModule.smul (op y) z = y.transpose * z := by rw [h₂]; intro y z; rfl
  change B.opModule.smul (op !![0, 1; 0, 0]) (B.module.smul !![0, 1; 0, 0] 1) =
    B.module.smul !![0, 1; 0, 0] (B.opModule.smul (op !![0, 1; 0, 0]) 1) at h
  rw [e₁, e₂, e₂, e₁] at h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end NonExample

end BimoduleSanity
