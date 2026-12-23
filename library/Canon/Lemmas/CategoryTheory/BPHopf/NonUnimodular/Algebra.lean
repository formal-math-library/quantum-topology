/-
A cocommutative Hopf algebra which is not unimodular.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.ModuleHopf
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The restricted enveloping algebra of the nonabelian two dimensional Lie algebra

Over the field with two elements let `U` be the restricted enveloping algebra of the Lie algebra
with `[x, y] = y`, in the basis `e = x`, `f = 1 + x`, `p = e y`, `q = f y`.  With the form
`p* + q*` and the element `p` it satisfies the axioms `(i1)`, `(i2)`, `(i3)`, `(i5)` of BP Hopf
algebras; the antipode moves `p`, and `(i2')` fails.

## Main results

* `CategoryTheory.BPHopfNonUnimodular.comul_integral`, `cointegral_mul`, `antipode_integral`,
  `cointegral_antipode_ne`, `mul_cointegral_ne`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped _root_.CategoryTheory.MonObj ComonObj HopfObj

namespace CategoryTheory.BPHopfNonUnimodular

open TensorProduct

/-- The field with two elements. -/
abbrev k : Type := ZMod 2

/-- The algebra, by its coordinates in the basis `e, f, p, q`. -/
@[ext]
structure U where
  /-- The coordinate at `e`. -/
  e : k
  /-- The coordinate at `f`. -/
  f : k
  /-- The coordinate at `p`. -/
  p : k
  /-- The coordinate at `q`. -/
  q : k

namespace U

instance : Zero U := ⟨⟨0, 0, 0, 0⟩⟩
instance : One U := ⟨⟨1, 1, 0, 0⟩⟩
instance : Add U := ⟨fun a b => ⟨a.e + b.e, a.f + b.f, a.p + b.p, a.q + b.q⟩⟩
instance : Neg U := ⟨fun a => ⟨-a.e, -a.f, -a.p, -a.q⟩⟩
instance : Mul U :=
  ⟨fun a b => ⟨a.e * b.e, a.f * b.f, a.e * b.p + a.p * b.f, a.f * b.q + a.q * b.e⟩⟩

/-- The coordinates of zero. -/
@[simp] theorem zero_def : (0 : U) = ⟨0, 0, 0, 0⟩ := rfl
/-- The coordinates of one. -/
@[simp] theorem one_def : (1 : U) = ⟨1, 1, 0, 0⟩ := rfl
/-- Sums are taken coordinatewise. -/
@[simp] theorem add_def (a b : U) : a + b = ⟨a.e + b.e, a.f + b.f, a.p + b.p, a.q + b.q⟩ := rfl
/-- Negatives are taken coordinatewise. -/
@[simp] theorem neg_def (a : U) : -a = ⟨-a.e, -a.f, -a.p, -a.q⟩ := rfl
/-- The product in coordinates. -/
@[simp] theorem mul_def (a b : U) :
    a * b = ⟨a.e * b.e, a.f * b.f, a.e * b.p + a.p * b.f, a.f * b.q + a.q * b.e⟩ := rfl

instance ring : Ring U :=
  Ring.ofMinimalAxioms (fun a b c => by ext <;> simp <;> ring) (fun a => by ext <;> simp)
    (fun a => by ext <;> exact neg_add_cancel _) (fun a b c => by ext <;> simp <;> ring)
    (fun a => by ext <;> simp) (fun a => by ext <;> simp)
    (fun a b c => by ext <;> simp <;> ring) (fun a b c => by ext <;> simp <;> ring)

/-- The scalars. -/
def scalar : k →+* U where
  toFun c := ⟨c, c, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

instance algebra : Algebra k U :=
  scalar.toAlgebra' fun c a => by ext <;> simp [scalar] <;> ring

/-- A scalar multiplies every coordinate. -/
theorem smul_def (c : k) (a : U) : c • a = ⟨c * a.e, c * a.f, c * a.p, c * a.q⟩ := by
  rw [Algebra.smul_def, show algebraMap k U c = ⟨c, c, 0, 0⟩ from rfl]
  ext <;> simp

/-- The coordinates. -/
def coords : U ≃ₗ[k] Fin 4 → k where
  toFun a := ![a.e, a.f, a.p, a.q]
  invFun c := ⟨c 0, c 1, c 2, c 3⟩
  map_add' a b := by funext i; fin_cases i <;> simp
  map_smul' c a := by funext i; fin_cases i <;> simp [smul_def]
  left_inv a := rfl
  right_inv c := by funext i; fin_cases i <;> rfl

/-- The basis `e, f, p, q`. -/
def basis : Module.Basis (Fin 4) k U := Module.Basis.ofEquivFun coords

/-- `e`. -/
def E : U := ⟨1, 0, 0, 0⟩
/-- `f = 1 + e`. -/
def F : U := ⟨0, 1, 0, 0⟩
/-- `p = e y`. -/
def P : U := ⟨0, 0, 1, 0⟩
/-- `q = f y`. -/
def Q : U := ⟨0, 0, 0, 1⟩

/-- The members of the basis. -/
theorem basis_eq (i : Fin 4) : basis i = ![E, F, P, Q] i := by
  rw [basis, Module.Basis.coe_ofEquivFun]
  apply coords.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- The unit is `e + f`. -/
@[simp] theorem one_eq : (E + F : U) = 1 := by ext <;> simp [E, F]
/-- The product of `e` and `e`. -/
@[simp] theorem E_mul_E : E * E = E := by ext <;> simp [E]
/-- The product of `e` and `f`. -/
@[simp] theorem E_mul_F : E * F = 0 := by ext <;> simp [E, F]
/-- The product of `e` and `p`. -/
@[simp] theorem E_mul_P : E * P = P := by ext <;> simp [E, P]
/-- The product of `e` and `q`. -/
@[simp] theorem E_mul_Q : E * Q = 0 := by ext <;> simp [E, Q]
/-- The product of `f` and `e`. -/
@[simp] theorem F_mul_E : F * E = 0 := by ext <;> simp [E, F]
/-- The product of `f` and `f`. -/
@[simp] theorem F_mul_F : F * F = F := by ext <;> simp [F]
/-- The product of `f` and `p`. -/
@[simp] theorem F_mul_P : F * P = 0 := by ext <;> simp [F, P]
/-- The product of `f` and `q`. -/
@[simp] theorem F_mul_Q : F * Q = Q := by ext <;> simp [F, Q]
/-- The product of `p` and `e`. -/
@[simp] theorem P_mul_E : P * E = 0 := by ext <;> simp [E, P]
/-- The product of `p` and `f`. -/
@[simp] theorem P_mul_F : P * F = P := by ext <;> simp [F, P]
/-- The product of `p` and `p`. -/
@[simp] theorem P_mul_P : P * P = 0 := by ext <;> simp [P]
/-- The product of `p` and `q`. -/
@[simp] theorem P_mul_Q : P * Q = 0 := by ext <;> simp [P, Q]
/-- The product of `q` and `e`. -/
@[simp] theorem Q_mul_E : Q * E = Q := by ext <;> simp [E, Q]
/-- The product of `q` and `f`. -/
@[simp] theorem Q_mul_F : Q * F = 0 := by ext <;> simp [F, Q]
/-- The product of `q` and `p`. -/
@[simp] theorem Q_mul_P : Q * P = 0 := by ext <;> simp [P, Q]
/-- The product of `q` and `q`. -/
@[simp] theorem Q_mul_Q : Q * Q = 0 := by ext <;> simp [Q]

attribute [-simp] zero_def one_def add_def neg_def mul_def

/-- The coproduct on the basis: `x` and `y` are primitive. -/
def comulBasis : Fin 4 → U ⊗[k] U :=
  ![E ⊗ₜ F + F ⊗ₜ E, E ⊗ₜ E + F ⊗ₜ F, P ⊗ₜ F + E ⊗ₜ Q + Q ⊗ₜ E + F ⊗ₜ P,
    E ⊗ₜ P + P ⊗ₜ E + F ⊗ₜ Q + Q ⊗ₜ F]

/-- The coproduct. -/
def comul : U →ₗ[k] U ⊗[k] U := basis.constr k comulBasis

/-- The counit. -/
def counit : U →ₗ[k] k where
  toFun a := a.f
  map_add' _ _ := rfl
  map_smul' c a := by simp [smul_def]

/-- The coproduct of `e`. -/
theorem comul_E : comul E = E ⊗ₜ F + F ⊗ₜ E :=
  (congrArg comul (basis_eq 0).symm).trans (basis.constr_basis k comulBasis 0)

/-- The coproduct of `f`. -/
theorem comul_F : comul F = E ⊗ₜ E + F ⊗ₜ F :=
  (congrArg comul (basis_eq 1).symm).trans (basis.constr_basis k comulBasis 1)

/-- The coproduct of `p`. -/
theorem comul_P : comul P = P ⊗ₜ F + E ⊗ₜ Q + Q ⊗ₜ E + F ⊗ₜ P :=
  (congrArg comul (basis_eq 2).symm).trans (basis.constr_basis k comulBasis 2)

/-- The coproduct of `q`. -/
theorem comul_Q : comul Q = E ⊗ₜ P + P ⊗ₜ E + F ⊗ₜ Q + Q ⊗ₜ F :=
  (congrArg comul (basis_eq 3).symm).trans (basis.constr_basis k comulBasis 3)

/-- The counit of `e`. -/
theorem counit_E : counit E = 0 := rfl
/-- The counit of `f`. -/
theorem counit_F : counit F = 1 := rfl
/-- The counit of `p`. -/
theorem counit_P : counit P = 0 := rfl
/-- The counit of `q`. -/
theorem counit_Q : counit Q = 0 := rfl

/-- Twice anything is zero. -/
theorem add_self {M : Type*} [AddCommGroup M] [Module k M] (x : M) : x + x = 0 := by
  rw [← two_smul k x, show (2 : k) = 0 from rfl, zero_smul]

/-- The coproduct of one. -/
theorem comul_one : comul 1 = 1 ⊗ₜ[k] 1 := by
  rw [← one_eq, map_add, comul_E, comul_F, TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.add_tmul]
  abel

/-- The coproduct is multiplicative. -/
theorem comul_mul (a b : U) : comul (a * b) = comul a * comul b := by
  have key : LinearMap.compr₂ (LinearMap.mul k U) comul =
      LinearMap.compl₁₂ (LinearMap.mul k (U ⊗[k] U)) comul comul :=
    basis.ext fun i => basis.ext fun j => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', basis_eq]
      fin_cases i <;> fin_cases j <;>
        simp [comul_E, comul_F, comul_P, comul_Q, add_mul, mul_add, add_self,
          Algebra.TensorProduct.tmul_mul_tmul] <;> abel_nf <;> simp [two_smul, add_self]
  exact congrArg (fun g => g a b) key

/-- The counit is multiplicative. -/
theorem counit_mul (a b : U) : counit (a * b) = counit a * counit b := rfl

/-- The antipode: it fixes `e` and exchanges `p` and `q`. -/
def antipode : U →ₗ[k] U where
  toFun a := ⟨a.e, a.f, a.q, a.p⟩
  map_add' a b := by simp [add_def]
  map_smul' c a := by simp [smul_def]

/-- The antipode of `e`. -/
theorem antipode_E : antipode E = E := rfl
/-- The antipode of `f`. -/
theorem antipode_F : antipode F = F := rfl
/-- The antipode of `p`. -/
theorem antipode_P : antipode P = Q := rfl
/-- The antipode of `q`. -/
theorem antipode_Q : antipode Q = P := rfl

instance bialgebra : Bialgebra k U :=
  letI : Coalgebra k U :=
    { comul := comul
      counit := counit
      coassoc := basis.ext fun i => by
        fin_cases i <;>
          simp [basis_eq, comul_E, comul_F, comul_P, comul_Q, TensorProduct.add_tmul,
            TensorProduct.tmul_add] <;> abel
      rTensor_counit_comp_comul := basis.ext fun i => by
        fin_cases i <;> simp [basis_eq, comul_E, comul_F, comul_P, comul_Q, counit_E, counit_F,
          counit_P, counit_Q]
      lTensor_counit_comp_comul := basis.ext fun i => by
        fin_cases i <;> simp [basis_eq, comul_E, comul_F, comul_P, comul_Q, counit_E, counit_F,
          counit_P, counit_Q] }
  Bialgebra.mk' k U rfl (fun {a b} => counit_mul a b) comul_one (fun {a b} => comul_mul a b)

/-- The coproduct of the bialgebra. -/
theorem coalgebra_comul : (Coalgebra.comul : U →ₗ[k] U ⊗[k] U) = comul := rfl

instance hopfAlgebra : HopfAlgebra k U where
  antipode := antipode
  mul_antipode_rTensor_comul := basis.ext fun i => by
    rw [coalgebra_comul]
    fin_cases i <;>
      simp [basis_eq, comul_E, comul_F, comul_P, comul_Q, antipode_E, antipode_F, antipode_P,
        antipode_Q, add_self, Algebra.linearMap_apply] <;>
      rfl
  mul_antipode_lTensor_comul := basis.ext fun i => by
    rw [coalgebra_comul]
    fin_cases i <;>
      simp [basis_eq, comul_E, comul_F, comul_P, comul_Q, antipode_E, antipode_F, antipode_P,
        antipode_Q, add_self, Algebra.linearMap_apply] <;>
      rfl

end U

open U

/-- The algebra as a Hopf algebra object among vector spaces. -/
@[reducible]
def hopf : HopfObj (ModuleCat.of k U) := moduleHopf k U

attribute [local instance] hopf

/-- The integral form `p* + q*`. -/
def lam : U →ₗ[k] k where
  toFun a := a.p + a.q
  map_add' a b := by simp [add_def]; ring
  map_smul' c a := by simp [smul_def]; ring

/-- The integral form as a morphism. -/
def integral : ModuleCat.of k U ⟶ 𝟙_ (ModuleCat.{0} k) := ModuleCat.ofHom lam

/-- The integral element `p`. -/
def cointegral : 𝟙_ (ModuleCat.{0} k) ⟶ ModuleCat.of k U :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k U P)

/-- The coproduct is cocommutative. -/
theorem comul_braiding : Δ[ModuleCat.of k U] ≫ (β_ _ _).hom = Δ[ModuleCat.of k U] :=
  ModuleCat.hom_ext <| U.basis.ext fun i => by
    change TensorProduct.comm k U U (U.comul (U.basis i)) = U.comul (U.basis i)
    fin_cases i <;> simp [basis_eq, comul_E, comul_F, comul_P, comul_Q] <;> abel

/-- The antipode is an involution. -/
theorem antipode_antipode : 𝒮[ModuleCat.of k U] ≫ 𝒮[ModuleCat.of k U] = 𝟙 _ :=
  ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl

/-- Axiom (i1). -/
theorem comul_integral : Δ[ModuleCat.of k U] ≫ ModuleCat.of k U ◁ integral ≫ (ρ_ _).hom =
    integral ≫ η[ModuleCat.of k U] :=
  ModuleCat.hom_ext <| U.basis.ext fun i => by
    change TensorProduct.rid k U (LinearMap.lTensor U lam (U.comul (U.basis i))) =
      algebraMap k U (lam (U.basis i))
    fin_cases i <;>
      simp [basis_eq, comul_E, comul_F, comul_P, comul_Q, show lam E = 0 from rfl,
        show lam F = 0 from rfl, show lam P = 1 from rfl, show lam Q = 1 from rfl] <;>
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- Axiom (i2). -/
theorem cointegral_mul : (λ_ (ModuleCat.of k U)).inv ≫ cointegral ▷ _ ≫ μ[ModuleCat.of k U] =
    ε[ModuleCat.of k U] ≫ cointegral :=
  ModuleCat.hom_ext <| LinearMap.ext fun a => by
    change ((1 : k) • P) * a = a.f • P
    rw [one_smul]
    ext <;> simp [P, U.mul_def, U.smul_def]

/-- Axiom (i3). -/
theorem cointegral_integral : cointegral ≫ integral = 𝟙 _ :=
  ModuleCat.hom_ext <| LinearMap.ext_ring <| by
    change lam ((1 : k) • P) = 1
    rw [one_smul]
    rfl

/-- Axiom (i5). -/
theorem antipode_integral : 𝒮[ModuleCat.of k U] ≫ integral = integral :=
  ModuleCat.hom_ext <| LinearMap.ext fun a => add_comm a.q a.p

/-- Axiom (i4) fails. -/
theorem cointegral_antipode_ne : cointegral ≫ 𝒮[ModuleCat.of k U] ≠ cointegral := fun h => by
  have h' := congrArg (fun g : 𝟙_ (ModuleCat.{0} k) ⟶ ModuleCat.of k U => (g.hom (1 : k)).p) h
  change (U.antipode ((1 : k) • P)).p = ((1 : k) • P).p at h'
  rw [one_smul] at h'
  exact absurd h' (by decide)

/-- The consequence (i2') fails: `f p = 0` although `ε f = 1`. -/
theorem mul_cointegral_ne : (ρ_ (ModuleCat.of k U)).inv ≫ _ ◁ cointegral ≫ μ[ModuleCat.of k U] ≠
    ε[ModuleCat.of k U] ≫ cointegral := fun h => by
  have h' := congrArg (fun g : ModuleCat.of k U ⟶ ModuleCat.of k U => (g.hom F).p) h
  change (F * ((1 : k) • P)).p = ((1 : k) • P).p at h'
  rw [one_smul] at h'
  exact absurd h' (by decide)

end CategoryTheory.BPHopfNonUnimodular
