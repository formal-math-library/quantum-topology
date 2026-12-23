/-
Free extensions of algebras as morphisms of schemes.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Free extensions are affine spaces

The spectrum of a free extension is smooth of relative dimension the number of variables and
surjective on points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace BunUnipotent

variable {k : Type u} [Field k] {A B : CommAlgCat.{u} k} {n : ℕ} {j : A ⟶ B} {x : Fin n → B}

/-- A free extension is isomorphic to the polynomial algebra. -/
theorem IsFreeExtension.exists_iso_mvPolynomial (hj : IsFreeExtension j x) :
    ∃ e : CommAlgCat.of k (MvPolynomial (Fin n) A) ≅ B,
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (MvPolynomial (Fin n) A)) ≫ e.hom = j := by
  have hP := isFreeExtension_mvPolynomial A n
  obtain ⟨h₁, ⟨h₁j, h₁x⟩, -⟩ := hP B j x
  obtain ⟨h₂, ⟨h₂j, h₂x⟩, -⟩ := hj _
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (MvPolynomial (Fin n) A))) MvPolynomial.X
  refine ⟨⟨h₁, h₂, ?_, ?_⟩, h₁j⟩
  · refine (hP _ _ MvPolynomial.X).unique ⟨?_, fun t ↦ ?_⟩ ⟨Category.comp_id _, fun t ↦ rfl⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h₂) h₁j).trans h₂j)
    · exact (congrArg h₂ (h₁x t)).trans (h₂x t)
  · refine (hj _ _ x).unique ⟨?_, fun t ↦ ?_⟩ ⟨Category.comp_id _, fun t ↦ rfl⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h₁) h₂j).trans h₁j)
    · exact (congrArg h₁ (h₂x t)).trans (h₁x t)

/-- The spectrum of a free extension is smooth of relative dimension the number of variables. -/
theorem IsFreeExtension.smoothOfRelativeDimension (hj : IsFreeExtension j x) :
    SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom j.hom.toRingHom)) := by
  obtain ⟨e, rfl⟩ := hj.exists_iso_mvPolynomial
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  let e' : MvPolynomial (Fin n) A ≃+* B :=
    { (CommAlgCat.algEquivOfIso e) with }
  change RingHom.IsStandardSmoothOfRelativeDimension n
    (e'.toRingHom.comp (algebraMap A (MvPolynomial (Fin n) A)))
  refine RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ e' ?_
  have h := Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial A (Fin n)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 h

/-- The spectrum of a free extension is surjective on points. -/
theorem IsFreeExtension.surjective_spec (hj : IsFreeExtension j x) :
    Surjective (Spec.map (CommRingCat.ofHom j.hom.toRingHom)) := by
  obtain ⟨h, ⟨hh, -⟩, -⟩ := hj A (𝟙 A) 0
  refine ⟨Function.RightInverse.surjective (g := Spec.map (CommRingCat.ofHom h.hom.toRingHom))
    fun a ↦ ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Spec.map_comp]
  have e : CommRingCat.ofHom j.hom.toRingHom ≫ CommRingCat.ofHom h.hom.toRingHom =
      𝟙 (CommRingCat.of A) :=
    CommRingCat.hom_ext (congrArg (fun φ : A ⟶ A ↦ φ.hom.toRingHom) hh)
  rw [e, Spec.map_id]
  rfl

end BunUnipotent
