import Canon.AlgebraicGeometry.DModule.Basic
import Canon.Algebra.Lie.Extension.Cocycle
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic


noncomputable section

open exteriorPower

namespace Algebra

variable (R A Λ M : Type*) [CommRing R] [CommRing A] [Algebra R A] [Ring Λ] [Algebra R Λ]
  [AddCommGroup M] [Module A M]

structure AlmostPolynomial [Module.Projective A M] [Module.Finite A M] where
  ι : A →ₐ[R] Λ
  F : ℕ → AddSubgroup Λ
  mono : Monotone F
  mul_mem {i j : ℕ} {x y : Λ} : x ∈ F i → y ∈ F j → x * y ∈ F (i + j)
  exhaustive (x : Λ) : ∃ i, x ∈ F i
  mem_zero_iff (x : Λ) : x ∈ F 0 ↔ x ∈ Set.range ι
  symbol (n : ℕ) : F n →+ SymmetricAlgebra A M
  symbol_ι (a : A) : symbol 0 ⟨ι a, (mem_zero_iff _).2 ⟨a, rfl⟩⟩ = algebraMap A _ a
  symbol_mul {m n : ℕ} (x : F m) (y : F n) :
    symbol (m + n) ⟨x * y, mul_mem x.2 y.2⟩ = symbol m x * symbol n y
  symbol_eq_zero_iff (n : ℕ) (x : F n) : symbol n x = 0 ↔ (x : Λ) = 0 ∨ ∃ m < n, (x : Λ) ∈ F m
  mem_pow_iff (n : ℕ) (s : SymmetricAlgebra A M) :
    s ∈ LinearMap.range (SymmetricAlgebra.ι A M) ^ n ↔ ∃ x, symbol n x = s

structure SplitAlmostPolynomial [Module.Projective A M] [Module.Finite A M] extends
    AlmostPolynomial R A Λ M where
  ψ : M →+ Λ
  ψ_mem (m : M) : ψ m ∈ F 1
  ψ_smul (a : A) (m : M) : ψ (a • m) = ι a * ψ m
  symbol_ψ (m : M) : symbol 1 ⟨ψ m, ψ_mem m⟩ = SymmetricAlgebra.ι A M m

variable {R A Λ M} [Module.Projective A M] [Module.Finite A M]

def SplitAlmostPolynomial.actionMap (P : SplitAlmostPolynomial R A Λ M) (E : Type*)
    [AddCommGroup E] [Module Λ E] [Module A E] (hE : ∀ (a : A) (e : E), P.ι a • e = a • e) :
    E →+ (M →ₗ[A] E) where
  toFun e :=
    { toFun := fun x => P.ψ x • e
      map_add' := fun x y => by simp only [map_add, add_smul]
      map_smul' := fun a x => by simp only [P.ψ_smul, mul_smul, hE, RingHom.id_apply] }
  map_zero' := by
    ext; simp only [smul_zero, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
  map_add' e e' := by
    ext; simp only [smul_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]

def leibnizFirstOrderAction {E : Type*} [AddCommGroup E] [Module A E] (φ : E →+ (M →ₗ[A] E))
    (δ : Derivation R A (Module.Dual A M))
    (_hφ : ∀ (a : A) (e : E), φ (a • e) = a • φ e + (δ a).smulRight e) (p : M × A) (e : E) : E :=
  φ e p.1 + p.2 • e

def SplitAlmostPolynomial.firstOrderAction (P : SplitAlmostPolynomial R A Λ M) {E : Type*}
    [AddCommGroup E] [Module Λ E] [Module A E] (hE : ∀ (a : A) (e : E), P.ι a • e = a • e)
    (p : M × A) (e : E) : E :=
  P.actionMap E hE e p.1 + p.2 • e

theorem SplitAlmostPolynomial.firstOrderAction_eq_leibnizFirstOrderAction
    (P : SplitAlmostPolynomial R A Λ M) {E : Type*} [AddCommGroup E] [Module Λ E] [Module A E]
    (hE : ∀ (a : A) (e : E), P.ι a • e = a • e) (δ : Derivation R A (Module.Dual A M))
    (hδ : ∀ (a : A) (e : E), P.actionMap E hE (a • e) = a • P.actionMap E hE e + (δ a).smulRight e)
    (p : M × A) (e : E) :
    P.firstOrderAction hE p e = leibnizFirstOrderAction (P.actionMap E hE) δ hδ p e :=
  rfl

theorem SplitAlmostPolynomial.leibnizFirstOrderAction_actionMap
    (P : SplitAlmostPolynomial R A Λ M) {E : Type*} [AddCommGroup E] [Module Λ E] [Module A E]
    (hE : ∀ (a : A) (e : E), P.ι a • e = a • e) (δ : Derivation R A (Module.Dual A M))
    (hδ : ∀ (a : A) (e : E), P.actionMap E hE (a • e) = a • P.actionMap E hE e + (δ a).smulRight e)
    (x : M) (a : A) (e : E) :
    leibnizFirstOrderAction (P.actionMap E hE) δ hδ (x, a) e = (P.ψ x + P.ι a) • e := by
  simp only [leibnizFirstOrderAction, actionMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, add_smul, hE]

variable {H : Type*} [AddCommGroup H] [Module A H] [Module R H]

def bracketOf (δ : Derivation R A H) (γK : H →+ ⋀[A]^2 H)
    (hγK : ∀ (c : A) (u : H), γK (c • u) = c • γK u + ιMulti A 2 ![u, δ c])
    (a b : Module.Dual A H) : Module.Dual A H where
  toFun u := pairingDual A H 2 (ιMulti A 2 ![a, b]) (γK u) + a (δ (b u)) - b (δ (a u))
  map_add' u v := by simp only [map_add]; ring
  map_smul' c u := by
    simp only [hγK, map_add, map_smul, smul_eq_mul, Derivation.leibniz, pairingDual_ιMulti_ιMulti,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RingHom.id_apply]
    ring

variable (R A H) in
structure AlmostPolynomialTriple [IsScalarTower R A H] [Module.Projective A H]
    [Module.Finite A H] where
  δ : Derivation R A H
  γ : H →+ (H →ₗ[A] ⋀[A]^2 H) × ⋀[A]^2 H
  γ_fst (u h : H) : (γ u).1 h = ιMulti A 2 ![u, h]
  γ_smul (b : A) (u : H) : γ (b • u) = (b • (γ u).1, b • (γ u).2 + (γ u).1 (δ b))
  jacobi (a b c : Module.Dual A H) :
    let br := bracketOf δ ((AddMonoidHom.snd _ _).comp γ) fun b u => by
      simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_snd, Function.comp_apply, γ_smul, γ_fst]
    br (br a b) c + br (br b c) a + br (br c a) b = 0

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] (𝒜 : ℤ → Submodule k B)

def gmInvariantDiffOp [GradedAlgebra 𝒜] : Subalgebra k (Module.End k B) where
  carrier := {P | P ∈ diffOp k B ∧ ∀ n, ∀ b ∈ 𝒜 n, P b ∈ 𝒜 n}
  mul_mem' hP hQ := ⟨(diffOp k B).mul_mem hP.1 hQ.1, fun n b hb => hP.2 n _ (hQ.2 n b hb)⟩
  add_mem' hP hQ :=
    ⟨(diffOp k B).add_mem hP.1 hQ.1, fun n b hb => add_mem (hP.2 n b hb) (hQ.2 n b hb)⟩
  algebraMap_mem' c := ⟨(diffOp k B).algebraMap_mem c, fun n b hb => by
    simpa only [Module.algebraMap_end_apply] using (𝒜 n).smul_mem c hb⟩

/-- The section `h` of the `G_m`-invariant differential operators that is the action of `-t d/dt`,
as in §7.11 of Beilinson and Drinfeld's text on Hitchin's integrable system: it is multiplication by
`-n` on the part `𝒜 n` of weight `n`, hence by `m` on the tensor power `L^m = 𝒜 (-m)`. The Euler
operator of the grading is `-h`. -/
def gradingOperator [GradedAlgebra 𝒜] : Module.End k B :=
  -(DirectSum.toModule k ℤ B fun n => (n : k) • (𝒜 n).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

end Algebra
