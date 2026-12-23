import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Quasi-isomorphisms into K-injective complexes

* `CochainComplex.exists_quasiIso_of_isKInjective`: two complexes quasi-isomorphic to a common
  third one, the second K-injective, are joined by a quasi-isomorphism.
-/

universe w

noncomputable section

open CategoryTheory

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A quasi-isomorphism out of a complex lifts, up to homotopy, every quasi-isomorphism from its
source to a K-injective complex to a quasi-isomorphism. -/
theorem exists_quasiIso_of_isKInjective {K L M : CochainComplex C ℤ} [M.IsKInjective] (ι : K ⟶ L)
    [QuasiIso ι] (ι' : K ⟶ M) [QuasiIso ι'] : ∃ φ : L ⟶ M, QuasiIso φ := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj L) M).surjective
    ((DerivedCategory.quotientCompQhIso C).hom.app L ≫ inv (DerivedCategory.Q.map ι) ≫
      DerivedCategory.Q.map ι' ≫ (DerivedCategory.quotientCompQhIso C).inv.app M)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective g
  refine ⟨φ, (DerivedCategory.isIso_Q_map_iff_quasiIso C φ).1 ?_⟩
  refine (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso C) φ).1 ?_
  change IsIso ((DerivedCategory.Qh (C := C)).map ((HomotopyCategory.quotient C _).map φ))
  rw [hg]
  infer_instance

end CochainComplex
