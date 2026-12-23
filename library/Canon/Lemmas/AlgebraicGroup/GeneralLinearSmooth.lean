/-
The general linear group is standard smooth of relative dimension n².
-/
import Canon.Lemmas.AlgebraicGroup.GeneralLinear
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Smoothness of general linear groups

The coordinate ring of `GL_n` over any ring is the localisation of the polynomial ring in `n²`
variables at the determinant, hence standard smooth of relative dimension `n²`.

* `Module.GeneralLinearBasis.exists_algEquiv_away_det`: the localisation.
* `Module.GeneralLinearBasis.isStandardSmoothOfRelativeDimension`: `GL_n`.
-/

noncomputable section

universe u

namespace Module.GeneralLinearBasis

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The coordinate ring of `GL_n` is the polynomial ring in the entries localised at the
determinant. -/
theorem exists_algEquiv_away_det :
    Nonempty (CoordRing R n ≃ₐ[R] Localization.Away
      (Matrix.of fun i j ↦ MvPolynomial.X (i, j) :
        Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R)).det) := by
  set D := (Matrix.of fun i j ↦ MvPolynomial.X (i, j) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R))
  let L := Localization.Away D.det
  let ι : MvPolynomial (Fin n × Fin n) R →ₐ[R] L := IsScalarTower.toAlgHom R _ L
  have hU : IsUnit (D.map ι) := by
    rw [Matrix.isUnit_iff_isUnit_det, show D.map ι = ι.toRingHom.mapMatrix D from rfl,
      ← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit D.det
  let φ : CoordRing R n →ₐ[R] L := (points R n L).symm hU.unit
  let g : MvPolynomial (Fin n × Fin n) R →ₐ[R] CoordRing R n := MvPolynomial.aeval fun x ↦
    (points R n (CoordRing R n) (AlgHom.id R _) : Matrix (Fin n) (Fin n) _) x.1 x.2
  have hg : D.map g = (points R n (CoordRing R n) (AlgHom.id R _) : Matrix (Fin n) (Fin n) _) := by
    ext i j
    simp [D, g]
  have hdet : ∀ y : Submonoid.powers D.det, IsUnit (g y) := by
    rintro ⟨y, k, rfl⟩
    show IsUnit (g (D.det ^ k))
    rw [map_pow, show g D.det = g.toRingHom D.det from rfl, RingHom.map_det,
      show g.toRingHom.mapMatrix D = D.map g from rfl, hg]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).pow k
  let ψ : L →ₐ[R] CoordRing R n := IsLocalization.liftAlgHom (M := Submonoid.powers D.det) hdet
  have hψ : ∀ x, ψ (ι x) = g x := fun x ↦ IsLocalization.lift_eq _ x
  have hφ : ∀ x, φ (g x) = ι x := by
    intro x
    refine DFunLike.congr_fun (f := φ.comp g) (MvPolynomial.algHom_ext fun x ↦ ?_) x
    have h := congrArg (fun U : (Matrix (Fin n) (Fin n) L)ˣ ↦
      (U : Matrix (Fin n) (Fin n) L) x.1 x.2) ((points R n L).apply_symm_apply hU.unit)
    simp only [IsUnit.unit_spec] at h
    simp only [AlgHom.comp_apply, g, MvPolynomial.aeval_X]
    exact h
  refine ⟨AlgEquiv.ofAlgHom φ ψ (IsLocalization.algHom_ext (Submonoid.powers D.det)
    (AlgHom.ext fun x ↦ ?_)) ((points R n _).injective (Units.ext (Matrix.ext fun i j ↦ ?_)))⟩
  · show φ (ψ (ι x)) = ι x
    rw [hψ, hφ]
  · have h : φ ((points R n (CoordRing R n) (AlgHom.id R _) : Matrix (Fin n) (Fin n) _) i j) =
        ι (MvPolynomial.X (i, j)) := by
      rw [← hφ]
      simp [g]
    show ψ (φ ((points R n (CoordRing R n) (AlgHom.id R _) : Matrix (Fin n) (Fin n) _) i j)) = _
    rw [h, hψ]
    simp [g]

/-- The general linear group is standard smooth of relative dimension `n²`. -/
theorem isStandardSmoothOfRelativeDimension :
    Algebra.IsStandardSmoothOfRelativeDimension (n ^ 2) R (CoordRing R n) := by
  obtain ⟨e⟩ := exists_algEquiv_away_det R n
  have h₁ := Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial R (Fin n × Fin n)
  rw [Nat.card_prod, Nat.card_fin, ← sq] at h₁
  have h₂ := fun r : MvPolynomial (Fin n × Fin n) R ↦
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := Localization.Away r) r
  set r := (Matrix.of fun i j ↦ MvPolynomial.X (i, j) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R)).det
  have := h₂ r
  have h₃ : Algebra.IsStandardSmoothOfRelativeDimension (n ^ 2) R (Localization.Away r) := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans (n ^ 2) 0 R
      (MvPolynomial (Fin n × Fin n) R) (Localization.Away r)
  exact .of_algEquiv (n ^ 2) e.symm

end Module.GeneralLinearBasis
