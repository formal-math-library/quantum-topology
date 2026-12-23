import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Cocycles of any degree as maps out of a shifted complex

A cocycle of degree `-d` from `K` to `L` is a map out of `K⟦d⟧`, and it is a coboundary exactly when
that map is homotopic to zero.

## Main results

* `CochainComplex.HomComplex.Cochain.exists_ofHom_eq_leftShift`
* `CochainComplex.HomComplex.Cochain.exists_δ_eq_of_homotopy_leftShift`
* `CochainComplex.HomComplex.Cochain.Q_map_eq_zero_of_δ_eq`
-/

open CategoryTheory Limits

universe w v u

namespace CochainComplex.HomComplex.Cochain

section

variable {C : Type u} [Category.{v} C] [Preadditive C] {K L : CochainComplex C ℤ} {d : ℤ}

/-- A cocycle of degree `-d` is a map out of the complex shifted by `d`. -/
theorem exists_ofHom_eq_leftShift (t : Cochain K L (-d))
    (ht : δ (-d) (-d + 1) t = 0) :
    ∃ φ : K⟦d⟧ ⟶ L, Cochain.ofHom φ = t.leftShift d 0 (neg_add_cancel d) :=
  ⟨Cocycle.homOf ((Cocycle.mk t _ rfl ht).leftShift d 0 (neg_add_cancel d)),
    Cocycle.cochain_ofHom_homOf_eq_coe _⟩

/-- A map out of the shifted complex is a cocycle of degree `-d`. -/
theorem exists_leftShift_eq_ofHom (φ : K⟦d⟧ ⟶ L) :
    ∃ t : Cochain K L (-d), (∀ p, δ (-d) p t = 0) ∧
      Cochain.ofHom φ = t.leftShift d 0 (neg_add_cancel d) := by
  refine ⟨((Cocycle.ofHom φ).leftUnshift (-d) (neg_add_cancel d)).1, fun p => ?_, ?_⟩
  · exact Cocycle.δ_eq_zero _ _
  · rw [Cocycle.leftUnshift_coe, leftShift_leftUnshift]
    rfl

/-- A cocycle whose map out of the shifted complex is homotopic to zero is a coboundary. -/
theorem exists_δ_eq_of_homotopy_leftShift {t : Cochain K L (-d)} {φ : K⟦d⟧ ⟶ L}
    (hφ : Cochain.ofHom φ = t.leftShift d 0 (neg_add_cancel d)) (h : Homotopy φ 0) :
    ∃ w : Cochain K L (-(d + 1)), δ (-(d + 1)) (-d) w = t := by
  obtain ⟨b, hb⟩ := equivHomotopy _ _ h
  rw [Cochain.ofHom_zero, add_zero, hφ] at hb
  refine ⟨d.negOnePow • b.leftUnshift (-(d + 1)) (by omega), ?_⟩
  rw [δ_units_smul, δ_leftUnshift b (-(d + 1)) (by omega) (-d) 0 (neg_add_cancel d), ← hb,
    leftUnshift_leftShift, smul_smul, Int.units_mul_self, one_smul]

end

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {K L : CochainComplex C ℤ} {d : ℤ}

/-- The map of a coboundary vanishes in the derived category. -/
theorem Q_map_eq_zero_of_δ_eq {t : Cochain K L (-d)} {φ : K⟦d⟧ ⟶ L}
    (hφ : Cochain.ofHom φ = t.leftShift d 0 (neg_add_cancel d)) {w : Cochain K L (-(d + 1))}
    (hw : δ (-(d + 1)) (-d) w = t) : DerivedCategory.Q.map φ = 0 := by
  have h : Cochain.ofHom φ =
      δ (-1) 0 (d.negOnePow • w.leftShift d (-1) (by omega)) + Cochain.ofHom 0 := by
    rw [Cochain.ofHom_zero, add_zero, δ_units_smul,
      δ_leftShift w d (-1) 0 (by omega) (-d) (neg_add_cancel d), hw, smul_smul,
      Int.units_mul_self, one_smul, hφ]
  exact (DerivedCategory.Q_map_eq_of_homotopy C
    ((Cochain.equivHomotopy φ 0).symm ⟨_, h⟩)).trans (Functor.map_zero _ _ _)

end CochainComplex.HomComplex.Cochain
