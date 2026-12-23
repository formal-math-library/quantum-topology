import Canon.Analysis.CStarAlgebra.CStarSeminorm
import Canon.Analysis.CStarAlgebra.CStarSeminorm.Defs
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.Star.Prod
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests of C*-seminorms and their completions
-/

noncomputable section

namespace CStarSeminormSanity

open scoped CStarAlgebra

/-- The modulus of the complex numbers is a C*-seminorm. -/
theorem exists_modulus : ∃ p : CStarSeminorm ℂ, ∀ z, p z = ‖z‖ :=
  ⟨.ofHom (StarAlgHom.id ℂ ℂ), fun _ => rfl⟩

/-- Evaluation at a coordinate gives a C*-seminorm of `ℂ × ℂ` that is not a norm. -/
theorem exists_fst : ∃ p : CStarSeminorm (ℂ × ℂ), ∀ z : ℂ × ℂ, p z = ‖z.1‖ :=
  ⟨.ofHom (StarAlgHom.fst ℂ ℂ ℂ), fun _ => rfl⟩

/-- The larger of the two moduli is a C*-norm of `ℂ × ℂ`; it is not multiplicative. -/
theorem exists_max : ∃ p : CStarSeminorm (ℂ × ℂ), ∀ z : ℂ × ℂ, p z = max ‖z.1‖ ‖z.2‖ :=
  ⟨.ofHom (StarAlgHom.id ℂ (ℂ × ℂ)), fun _ => rfl⟩

/-- The sum of the moduli of the coordinates is a submultiplicative norm on `ℂ × ℂ`, but no
C*-seminorm. -/
theorem sum_not_cstarSeminorm :
    ¬∃ p : CStarSeminorm (ℂ × ℂ), ∀ z : ℂ × ℂ, p z = ‖z.1‖ + ‖z.2‖ := by
  rintro ⟨p, hp⟩
  have h := p.map_star_mul_self (1, 1)
  rw [hp, hp] at h
  norm_num at h

/-- Twice the modulus is no C*-seminorm. -/
theorem two_mul_not_cstarSeminorm : ¬∃ p : CStarSeminorm ℂ, ∀ z, p z = 2 * ‖z‖ := by
  rintro ⟨p, hp⟩
  have h := p.map_star_mul_self 1
  rw [hp, hp] at h
  norm_num at h

/-- A C*-seminorm is at most `1` at the unit. -/
theorem map_one_le {S : Type} [Ring S] [Algebra ℂ S] [StarRing S] (p : CStarSeminorm S) :
    p 1 = 0 ∨ p 1 = 1 := by
  have h := p.map_star_mul_self 1
  rw [star_one, one_mul, sq] at h
  rcases eq_or_ne (p 1) 0 with h0 | h0
  · exact .inl h0
  · exact .inr (mul_left_cancel₀ h0 (by rw [mul_one]; exact h.symm))

/-- Completing kills exactly the elements of seminorm zero. -/
theorem toCompletion_eq_zero_iff {S : Type} [Ring S] [Algebra ℂ S] [StarRing S]
    (p : CStarSeminorm S) (x : S) : p.toCompletion x = 0 ↔ p x = 0 := by
  rw [← norm_eq_zero, p.norm_toCompletion]

/-- The completion for a norm of a complete algebra adds nothing. -/
theorem toCompletion_bijective {A : Type} [CStarAlgebra A] :
    Function.Bijective (CStarSeminorm.ofHom (StarAlgHom.id ℂ A)).toCompletion := by
  set p := CStarSeminorm.ofHom (StarAlgHom.id ℂ A)
  have hiso : Isometry p.toCompletion :=
    AddMonoidHomClass.isometry_of_norm p.toCompletion fun x => p.norm_toCompletion x
  refine ⟨hiso.injective, ?_⟩
  rw [← Set.range_eq_univ]
  exact (hiso.isClosedEmbedding.isClosed_range.closure_eq).symm.trans
    p.denseRange_toCompletion.closure_eq

/-- The norm of a C*-algebra, commutative or not, is a C*-seminorm. -/
theorem exists_norm (A : Type) [CStarAlgebra A] : ∃ p : CStarSeminorm A, ∀ a, p a = ‖a‖ :=
  ⟨.ofHom (StarAlgHom.id ℂ A), fun _ => rfl⟩

/-- The operator norm of two-by-two operators is a C*-seminorm with a square-zero element of
positive seminorm, so the identity needs the adjoint. -/
theorem exists_sq_zero :
    ∃ p : CStarSeminorm (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ∃ x, x * x = 0 ∧ p x ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_norm (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  refine ⟨p, (innerSL ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).smulRight
    (EuclideanSpace.single 1 1), ?_, fun h => ?_⟩
  · ext v i
    simp [EuclideanSpace.inner_single_left]
  · rw [hp] at h
    have h' := DFunLike.congr_fun (norm_eq_zero.1 h) (EuclideanSpace.single 0 1)
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h'
    simp at this

/-- The adjoint is isometric for every C*-seminorm. -/
theorem map_star {S : Type} [Ring S] [Algebra ℂ S] [StarRing S] (p : CStarSeminorm S) (x : S) :
    p (star x) = p x :=
  p.map_star x

/-- The zero function is a C*-seminorm: the definition asks for no unit of seminorm `1`. -/
theorem exists_zero : ∃ p : CStarSeminorm ℂ, ∀ z, p z = 0 :=
  ⟨{ toFun := fun _ => 0, map_zero' := rfl, add_le' := by simp, neg' := by simp,
     smul' := by simp, map_mul_le' := by simp, map_star_mul_self' := by simp }, fun _ => rfl⟩

/-- The `ℓ¹` norm of the group algebra of the group with two elements, written on `ℂ × ℂ` by the
two characters, is a submultiplicative norm with isometric adjoint that satisfies the C*-identity
at self-adjoint elements, but it is no C*-seminorm. -/
theorem groupNorm_not_cstarSeminorm :
    ¬∃ p : CStarSeminorm (ℂ × ℂ), ∀ z : ℂ × ℂ,
      p z = ‖z.1 + z.2‖ / 2 + ‖z.1 - z.2‖ / 2 := by
  rintro ⟨p, hp⟩
  have h := p.map_star_mul_self (1, Complex.I)
  rw [hp, hp] at h
  simp [Complex.norm_def, Complex.normSq_apply] at h

/-- For a `*`-algebra the C*-seminorms are exactly the functions `x ↦ ‖φ x‖` of the
`*`-homomorphisms `φ` into C*-algebras. -/
theorem exists_iff_exists_hom {S : Type} [Ring S] [Algebra ℂ S] [StarRing S] [StarModule ℂ S]
    (f : S → ℝ) : (∃ p : CStarSeminorm S, ∀ x, p x = f x) ↔
      ∃ (A : Type) (_ : CStarAlgebra A) (φ : S →⋆ₐ[ℂ] A), ∀ x, ‖φ x‖ = f x :=
  ⟨fun ⟨p, hp⟩ => ⟨p.Completion, inferInstance, p.toCompletion, fun x =>
    (p.norm_toCompletion x).trans (hp x)⟩, fun ⟨_, _, φ, hφ⟩ => ⟨.ofHom φ, hφ⟩⟩

/-- Any homomorphism dominated by the seminorm extends in just one way to the completion. -/
theorem existsUnique_extend {S B : Type} [Ring S] [Algebra ℂ S] [StarRing S] [StarModule ℂ S]
    [CStarAlgebra B] (p : CStarSeminorm S) (φ : S →⋆ₐ[ℂ] B) (h : ∀ x, ‖φ x‖ ≤ p x) :
    ∃! ψ : p.Completion →⋆ₐ[ℂ] B, ∀ x, ψ (p.toCompletion x) = φ x :=
  ⟨p.extend φ h, p.extend_toCompletion φ h, fun _ hψ => p.hom_ext fun x => by
    rw [hψ, p.extend_toCompletion]⟩

end CStarSeminormSanity

end
