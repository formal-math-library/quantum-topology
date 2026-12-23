import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.Tactic.FinCases

noncomputable section

open Matrix Matrix.GeneralLinearGroup MvPolynomial CategoryTheory groupCohomology

namespace Matrix.GeneralLinearGroup.TangentWideningCentralizerAction

/-- `2 = 0` in the algebraic closure of `𝔽₂`.
Catalogue: qt-con-induced-s-action-on-group-cohomology-h-1-ad. -/
theorem two_eq_zero_algebraicClosure : (2 : AlgebraicClosure (ZMod 2)) = 0 :=
  CharTwo.two_eq_zero

/-- The field of the instance is not `ℂ`: there is no ring isomorphism from the algebraic closure
of `𝔽₂` onto `ℂ`, since `2 = 0` on one side and `2 ≠ 0` on the other.
Catalogue: qt-con-induced-s-action-on-group-cohomology-h-1-ad. -/
theorem not_nonempty_ringEquiv_complex :
    ¬ Nonempty (AlgebraicClosure (ZMod 2) ≃+* ℂ) := by
  rintro ⟨e⟩
  have h := congrArg e two_eq_zero_algebraicClosure
  rw [map_ofNat, map_zero] at h
  exact two_ne_zero h

/-- Every matrix lies in the Lie algebra of `GL_m(K)`, `K` infinite.
Catalogue: qt-con-induced-s-action-on-group-cohomology-h-1-ad. -/
theorem mem_lieAlgebra_top {m K : Type} [Fintype m] [DecidableEq m] [Field K] [Infinite K]
    (X : Matrix m m K) : X ∈ lieAlgebra (⊤ : Subgroup (GL m K)) := by
  rw [mem_lieAlgebra]
  intro p hp
  have : p = 0 := MvPolynomial.eq_of_eval_eq_on_gl fun g => by
    rw [hp g (Subgroup.mem_top g), map_zero]
  simp [this]

/-- `u = [[1, 1], [0, 1]] ∈ GL₂(K₂)`, with inverse `[[1, -1], [0, 1]]`.
Catalogue: qt-con-induced-s-action-on-group-cohomology-h-1-ad. -/
def ugTwo : GL (Fin 2) (AlgebraicClosure (ZMod 2)) := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
  by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `E₁₀ = [[0, 0], [1, 0]] ∈ 𝔤𝔩₂(K₂)`.
Catalogue: qt-con-induced-s-action-on-group-cohomology-h-1-ad. -/
def e10Two : lieAlgebra (⊤ : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2)))) :=
  ⟨!![0, 0; 1, 0], mem_lieAlgebra_top _⟩

/-- `u` stabilizes the trivial representation `ℤ → GL₂(K₂)`.
Catalogue: qt-con-induced-s-action-on-group-cohomology-h-1-ad. -/
def ugStabTwo : repCentralizer (1 : Multiplicative ℤ →*
    (⊤ : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2))))) :=
  ⟨⟨ugTwo, Subgroup.mem_top _⟩, by
    rw [repCentralizer, Subgroup.mem_centralizer_iff]
    rintro _ ⟨γ, rfl⟩
    simp⟩

/-- `u E₁₀ u⁻¹ = [[1, 1], [1, 1]]` in characteristic `2`.
Catalogue: qt-con-induced-s-action-on-group-cohomology-h-1-ad. -/
theorem adCentralizerEnd_ugTwo :
    (((adCentralizerEnd (1 : Multiplicative ℤ →*
        (⊤ : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2))))) ugStabTwo).hom e10Two :
      lieAlgebra (⊤ : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2))))) :
        Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod 2))) = !![1, 1; 1, 1] := by
  show (ugTwo : Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod 2))) *
    (!![0, 0; 1, 0] * ((ugTwo⁻¹ : GL (Fin 2) (AlgebraicClosure (ZMod 2))) :
      Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod 2)))) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ugTwo, Matrix.mul_apply, Fin.sum_univ_two, -Matrix.coe_units_inv, CharTwo.neg_eq]

/-- The `S_ρ`-action on `H¹(Γ, Ad ρ)` is induced by `σ ↦ Ad(s) ∘ σ` on cocycles, for any `Γ`, `G`.
Catalogue: qt-con-induced-s-action-on-group-cohomology-h-1-ad. -/
theorem H1π_comp_h1CentralizerAction {n k : Type} [Fintype n] [DecidableEq n] [Field k]
    [IsAlgClosed k] {Γ : Type} [Group Γ] {G : Subgroup (GL n k)} (ρ : Γ →* G)
    (s : repCentralizer ρ) :
    H1π (adRep ρ) ≫ h1CentralizerAction ρ s =
      mapCocycles₁ (MonoidHom.id Γ) (adCentralizerEnd ρ s) ≫ H1π (adRep ρ) := by
  have key : ∀ {A : Rep k Γ} (φ : A ⟶ A), H1π A ≫ (groupCohomology.functor k Γ 1).map φ =
      mapCocycles₁ (MonoidHom.id Γ) φ ≫ H1π A := fun φ => H1π_comp_map (MonoidHom.id Γ) φ
  exact key (adCentralizerEnd ρ s)

/-- The witness. (1) At `k = K₂`, the algebraic closure of `𝔽₂`, `G = GL₂(K₂)`, `Γ = ℤ`, `ρ = 1`:
`u ∈ S_ρ` acts on `Ad ρ` by `E₁₀ ↦ [[1, 1], [1, 1]]`, and on `H¹(ℤ, Ad ρ)` by the map that
`Ad(u)` induces through `H1π`; (2) at that same instance the field is not `ℂ`.
Catalogue: qt-con-induced-s-action-on-group-cohomology-h-1-ad. -/
theorem widening_centralizerAction_charTwo :
    (((adCentralizerEnd (1 : Multiplicative ℤ →*
        (⊤ : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2))))) ugStabTwo).hom e10Two :
      lieAlgebra (⊤ : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2))))) :
        Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod 2))) = !![1, 1; 1, 1] ∧
    H1π (adRep (1 : Multiplicative ℤ →*
        (⊤ : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2)))))) ≫
      h1CentralizerAction (1 : Multiplicative ℤ →*
        (⊤ : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2))))) ugStabTwo =
      mapCocycles₁ (MonoidHom.id (Multiplicative ℤ)) (adCentralizerEnd (1 : Multiplicative ℤ →*
        (⊤ : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2))))) ugStabTwo) ≫
        H1π (adRep (1 : Multiplicative ℤ →*
          (⊤ : Subgroup (GL (Fin 2) (AlgebraicClosure (ZMod 2)))))) ∧
    ¬ Nonempty (AlgebraicClosure (ZMod 2) ≃+* ℂ) :=
  ⟨adCentralizerEnd_ugTwo, H1π_comp_h1CentralizerAction _ _, not_nonempty_ringEquiv_complex⟩

end Matrix.GeneralLinearGroup.TangentWideningCentralizerAction
