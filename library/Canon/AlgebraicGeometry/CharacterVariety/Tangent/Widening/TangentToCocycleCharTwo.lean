import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial

noncomputable section

open Matrix Matrix.GeneralLinearGroup MvPolynomial groupCohomology

namespace Matrix.GeneralLinearGroup.TangentWideningTangentToCocycle

/-- `2 = 0` in the algebraic closure of `𝔽₂`.
Catalogue: qt-con-the-map-psi-rho-from-the-tangent-space-to-the-cocycle-group. -/
theorem two_eq_zero_algebraicClosure : (2 : AlgebraicClosure (ZMod 2)) = 0 :=
  CharTwo.two_eq_zero

/-- The field of the instance is not `ℂ`: there is no ring isomorphism from the algebraic closure
of `𝔽₂` onto `ℂ`, since `2 = 0` on one side and `2 ≠ 0` on the other.
Catalogue: qt-con-the-map-psi-rho-from-the-tangent-space-to-the-cocycle-group. -/
theorem not_nonempty_ringEquiv_complex :
    ¬ Nonempty (AlgebraicClosure (ZMod 2) ≃+* ℂ) := by
  rintro ⟨e⟩
  have h := congrArg e two_eq_zero_algebraicClosure
  rw [map_ofNat, map_zero] at h
  exact two_ne_zero h

section General

universe u

variable {n k : Type u} [Fintype n] [DecidableEq n] [Field k]
  {Γ : Type u} [Group Γ] {G : Subgroup (GL n k)}

/-- The classifying map of `ρ'` sends `x^γ_ij` to `ρ'(γ)ᵢⱼ`.
Catalogue: qt-con-the-map-psi-rho-from-the-tangent-space-to-the-cocycle-group. -/
theorem lift_universalMatrix {A : Type u} [CommRing A] [Algebra k A] (ρ' : Γ →* points G A)
    (γ : Γ) (i j : n) :
    RepresentationAlgebra.lift ρ' (RepresentationAlgebra.universalMatrix γ i j) =
      ((ρ' γ : GL n A) : Matrix n n A) i j := by
  show aeval (fun x : Γ × n × n => ((ρ' x.1 : GL n A) : Matrix n n A) x.2.1 x.2.2)
    (X (γ, i, j)) = _
  exact aeval_X _ _

/-- `Φ_ρ(σ)(x^γ_ij) = (σ(γ) ρ(γ))ᵢⱼ`.
Catalogue: qt-con-the-map-psi-rho-from-the-tangent-space-to-the-cocycle-group. -/
theorem cocycleToTangent_universalMatrix [IsAlgClosed k] (ρ : Γ →* G)
    (σ : cocycles₁ (adRep ρ)) (γ : Γ) (i j : n) :
    (cocycleToTangent ρ σ : RepresentationAlgebra Γ G →ₗ[k] k)
        (RepresentationAlgebra.universalMatrix γ i j) =
      (((σ γ : lieAlgebra G) : Matrix n n k) * ((ρ γ : GL n k) : Matrix n n k)) i j := by
  show TrivSqZeroExt.snd (RepresentationAlgebra.lift (A := DualNumber k) _
    (RepresentationAlgebra.universalMatrix γ i j)) = _
  rw [lift_universalMatrix]
  show TrivSqZeroExt.snd (((Matrix.of fun i j =>
      (((1 : Matrix n n k) i j, (σ γ : Matrix n n k) i j) : DualNumber k) :
        Matrix n n (DualNumber k)) *
    (Matrix.of fun i j => ((((ρ γ : GL n k) : Matrix n n k) i j, 0) : DualNumber k) :
      Matrix n n (DualNumber k))) i j) = _
  simp only [Matrix.mul_apply, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  refine Finset.sum_congr rfl fun l _ => ?_
  change (1 : Matrix n n k) i l * 0 + (σ γ : Matrix n n k) i l *
    ((ρ γ : GL n k) : Matrix n n k) l j = _
  rw [mul_zero, zero_add]

/-- `Ψ_ρ(τ)(γ) = τ(x^γ) ρ(γ)⁻¹`.
Catalogue: qt-con-the-map-psi-rho-from-the-tangent-space-to-the-cocycle-group. -/
theorem tangentToCocycle_apply [IsAlgClosed k] (ρ : Γ →* G) (τ : repTangentSpace ρ) (γ : Γ) :
    ((tangentToCocycle ρ τ γ : lieAlgebra G) : Matrix n n k) =
      (RepresentationAlgebra.universalMatrix γ).map (τ : RepresentationAlgebra Γ G →ₗ[k] k) *
        (((ρ γ : GL n k)⁻¹ : GL n k) : Matrix n n k) := rfl

end General

/-- Every matrix lies in the Lie algebra of `GL_m(K)`, `K` infinite.
Catalogue: qt-con-the-map-psi-rho-from-the-tangent-space-to-the-cocycle-group. -/
theorem mem_lieAlgebra_top {m K : Type} [Fintype m] [DecidableEq m] [Field K] [Infinite K]
    (X : Matrix m m K) : X ∈ lieAlgebra (⊤ : Subgroup (GL m K)) := by
  rw [mem_lieAlgebra]
  intro p hp
  have : p = 0 := MvPolynomial.eq_of_eval_eq_on_gl fun g => by
    rw [hp g (Subgroup.mem_top g), map_zero]
  simp [this]

/-- `1 ∈ 𝔤𝔩₁(K₂)`.
Catalogue: qt-con-the-map-psi-rho-from-the-tangent-space-to-the-cocycle-group. -/
def oneLie : lieAlgebra (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))) :=
  ⟨1, mem_lieAlgebra_top _⟩

/-- The cocycle `ℤ/2 → 𝔤𝔩₁(K₂)`, `γ ↦ γ · 1` (a homomorphism, `Ad` of the trivial representation
being trivial); it exists because `2 = 0` in `K₂`.
Catalogue: qt-con-the-map-psi-rho-from-the-tangent-space-to-the-cocycle-group. -/
def sigmaTwo : cocycles₁ (adRep (1 : Multiplicative (ZMod 2) →*
    (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))))) :=
  ⟨fun γ => ZMod.castHom (dvd_refl 2) (AlgebraicClosure (ZMod 2)) (Multiplicative.toAdd γ) •
      oneLie,
    (mem_cocycles₁_iff _).2 fun g h => by
      have h1 : (adRep (1 : Multiplicative (ZMod 2) →*
          (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))))).ρ g = 1 := by
        change adRepresentation (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2))))
          ((1 : Multiplicative (ZMod 2) →*
            (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2))))) g) = 1
        rw [MonoidHom.one_apply, map_one]
      rw [h1, Module.End.one_apply, toAdd_mul, map_add, add_smul, add_comm]⟩

/-- The tangent vector `τ = Φ_ρ(σ)` at `ρ = 1 : ℤ/2 → GL₁(K₂)`, `σ` the cocycle `1 ↦ 1`.
Catalogue: qt-con-the-map-psi-rho-from-the-tangent-space-to-the-cocycle-group. -/
def tauTwo : repTangentSpace (1 : Multiplicative (ZMod 2) →*
    (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2))))) :=
  cocycleToTangent _ sigmaTwo

/-- The witness. (1) At `k = K₂`, the algebraic closure of `𝔽₂`, `G = GL₁(K₂)`, `Γ = ℤ/2`,
`ρ = 1`: the tangent vector `τ` has `τ(x^g_{00}) = 1` (so `T_ρ Hom(ℤ/2, GL₁) ≠ 0`), and
`Ψ_ρ(τ)(g) = 1 ∈ 𝔤𝔩₁(K₂)`; (2) at that same instance the field is not `ℂ`.
Catalogue: qt-con-the-map-psi-rho-from-the-tangent-space-to-the-cocycle-group. -/
theorem widening_tangentToCocycle_charTwo :
    (tauTwo : RepresentationAlgebra (Multiplicative (ZMod 2))
        (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))) →ₗ[AlgebraicClosure (ZMod 2)]
          AlgebraicClosure (ZMod 2))
        (RepresentationAlgebra.universalMatrix (Multiplicative.ofAdd 1) 0 0) = 1 ∧
    ((tangentToCocycle (1 : Multiplicative (ZMod 2) →*
        (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2))))) tauTwo
          (Multiplicative.ofAdd 1) :
        lieAlgebra (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2))))) :
      Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 2))) = 1 ∧
    ¬ Nonempty (AlgebraicClosure (ZMod 2) ≃+* ℂ) := by
  have hτ : (tauTwo : RepresentationAlgebra (Multiplicative (ZMod 2))
        (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))) →ₗ[AlgebraicClosure (ZMod 2)]
          AlgebraicClosure (ZMod 2))
        (RepresentationAlgebra.universalMatrix (Multiplicative.ofAdd 1) 0 0) = 1 := by
    refine (cocycleToTangent_universalMatrix _ sigmaTwo _ 0 0).trans ?_
    change ((ZMod.castHom (dvd_refl 2) (AlgebraicClosure (ZMod 2)) 1 •
      (1 : Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 2)))) * 1 :
        Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 2))) 0 0 = 1
    simp
  refine ⟨hτ, ?_, not_nonempty_ringEquiv_complex⟩
  rw [tangentToCocycle_apply]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, hτ]

end Matrix.GeneralLinearGroup.TangentWideningTangentToCocycle
