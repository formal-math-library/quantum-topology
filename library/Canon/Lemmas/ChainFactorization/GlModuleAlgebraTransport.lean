/-
Transport of module algebra structures along an isomorphism.
-/
import Canon.QuantumGroup.QuantumQuiver.Action

/-!
# Transport of quantum `gl_d`-actions along an isomorphism of algebras

An isomorphism of algebras carries a module algebra structure, a standard action and the
equivariance through quantum Frobenius from one algebra to the other.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace QuantumGroup

open SourceTargetQuiver ReductiveDatum

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ}
  {A A' : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']

/-- A module algebra structure carried along an isomorphism. -/
def congrModuleAlgebra {H : Type*} [Ring H] [Bialgebra ℂ H] (M : Bialgebra.ModuleAlgebra ℂ H A)
    (e : A ≃ₐ[ℂ] A') : Bialgebra.ModuleAlgebra ℂ H A' where
  act := (e.toLinearEquiv.conjAlgEquiv ℂ).toAlgHom.comp M.act
  act_mul h a b := by
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    refine Eq.trans (b := e (M.act h (a * b))) (by simp [LinearEquiv.conjAlgEquiv_apply]) ?_
    rw [M.act_mul]
    generalize Coalgebra.comul (R := ℂ) h = x
    induction x with
    | zero => simp
    | tmul x y => simp [LinearEquiv.conjAlgEquiv_apply]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  act_one h := by
    simp [LinearEquiv.conjAlgEquiv_apply, M.act_one]

/-- The action carried along an isomorphism, on the image of an element. -/
@[simp]
theorem congrModuleAlgebra_apply {H : Type*} [Ring H] [Bialgebra ℂ H]
    (M : Bialgebra.ModuleAlgebra ℂ H A) (e : A ≃ₐ[ℂ] A') (h : H) (a : A) :
    (congrModuleAlgebra M e).act h (e a) = e (M.act h a) := by
  simp [congrModuleAlgebra, LinearEquiv.conjAlgEquiv_apply]

/-- A `U_q^L(gl_d)`-module algebra carried along an isomorphism. -/
def QuantumGlModuleAlgebra.congr (ρ : QuantumGlModuleAlgebra q d A) (e : A ≃ₐ[ℂ] A') :
    QuantumGlModuleAlgebra q d A' where
  fullAtVertex v := congrModuleAlgebra (ρ.fullAtVertex v) e
  commute_full v w hvw h h' := LinearMap.ext fun a => by
    obtain ⟨a, rfl⟩ := e.surjective a
    simp only [Module.End.mul_apply, congrModuleAlgebra_apply]
    exact congrArg e (DFunLike.congr_fun (ρ.commute_full v w hvw h h').eq a)

omit [DecidableEq Q.I₀] in
theorem QuantumGlModuleAlgebra.atVertex_congr_apply (ρ : QuantumGlModuleAlgebra q d A)
    (e : A ≃ₐ[ℂ] A') (v : Q.I₀) (h) (a : A) :
    ((ρ.congr e).atVertex v).act h (e a) = e ((ρ.atVertex v).act h a) :=
  congrModuleAlgebra_apply (ρ.fullAtVertex v) e _ a

/-- An isomorphism fixing the generators carries a standard action to a standard action. -/
theorem IsStandardAction.congr {G : Q.MatrixFamily d A} {G' : Q.MatrixFamily d A'}
    {ρ : QuantumGlModuleAlgebra q d A} (hρ : IsStandardAction G ρ) (e : A ≃ₐ[ℂ] A')
    (hG : ∀ x i j, e (G x i j) = G' x i j) : IsStandardAction G' (ρ.congr e) := by
  refine ⟨?_, fun w x i j μ n => ?_, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 2 =>
    rw [← hG, ← map_smul, ← hρ.act_binom]
    exact congrModuleAlgebra_apply (ρ.fullAtVertex w) e _ _
  all_goals
    intros
    simp only [← hG, ρ.atVertex_congr_apply, hρ.act_K, hρ.act_E, hρ.act_F, hρ.act_E_two,
      hρ.act_F_two, map_smul, map_add, apply_dite e, map_zero]
  rename_i hn
  exact ⟨by rw [(hρ.act_high _ _ _ _ _ _ hn).1, map_zero],
    by rw [(hρ.act_high _ _ _ _ _ _ hn).2, map_zero]⟩

/-- The law of `IsFrobeniusEquivariant` for the quantum groups without the divided powers of the
torus. -/
def IsRestrictedEquivariant {Z : Type*} [Ring Z] [Algebra ℂ Z] (σ : GlModuleAlgebra d Z)
    (ρ : QuantumGlModuleAlgebra q d A) (φ : Z →ₐ[ℂ] A) : Prop :=
  ∀ v h z, (ρ.atVertex v).act h (φ z) =
    φ ((σ.atVertex v).act ((gl (d v)).quantumFrobenius q h) z)

omit [DecidableEq Q.I₀] in
/-- An isomorphism carries an equivariant map to an equivariant map. -/
theorem IsRestrictedEquivariant.congr {Z : Type*} [Ring Z] [Algebra ℂ Z] {σ : GlModuleAlgebra d Z}
    {ρ : QuantumGlModuleAlgebra q d A} {φ : Z →ₐ[ℂ] A} (h : IsRestrictedEquivariant σ ρ φ)
    (e : A ≃ₐ[ℂ] A') : IsRestrictedEquivariant σ (ρ.congr e) (e.toAlgHom.comp φ) :=
  fun v x z => (ρ.atVertex_congr_apply e v x (φ z)).trans (congrArg e (h v x z))

omit [DecidableEq Q.I₀] in
/-- An equivariant map before a map that is equivariant through quantum Frobenius. -/
theorem IsFrobeniusEquivariant.comp {Z Z' : Type*} [Ring Z] [Algebra ℂ Z] [Ring Z'] [Algebra ℂ Z']
    {σ : GlModuleAlgebra d Z} {σ' : GlModuleAlgebra d Z'} {ρ : QuantumGlModuleAlgebra q d A}
    {φ : Z →ₐ[ℂ] A} (h : IsFrobeniusEquivariant σ ρ φ) (χ : Z' →ₐ[ℂ] Z)
    (hχ : ∀ v u z, χ ((σ'.atVertex v).act u z) = (σ.atVertex v).act u (χ z)) :
    IsFrobeniusEquivariant σ' ρ (φ.comp χ) :=
  fun v x z => (h v x (χ z)).trans (congrArg φ (hχ v _ z).symm)

end QuantumGroup

end
