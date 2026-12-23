import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Orthogonality in the derived category from an endomorphism of the identity

If a natural endomorphism of the identity of an abelian category is zero on the terms of one
complex and the identity on those of another, there is no non-zero map from the first to the
second in the derived category.  For a decomposition of the category into blocks this says that
complexes in different blocks are orthogonal.

## Main results

* `DerivedCategory.eq_zero_of_natTrans`.
-/

universe w v u

open CategoryTheory Limits

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **Complexes in different blocks are orthogonal.** -/
theorem eq_zero_of_natTrans (ε : 𝟭 C ⟶ 𝟭 C) {K L : CochainComplex C ℤ}
    (hK : ∀ i, ε.app (K.X i) = 0) (hL : ∀ i, ε.app (L.X i) = 𝟙 _) (f : Q.obj K ⟶ Q.obj L) :
    f = 0 := by
  let τ : 𝟭 (CochainComplex C ℤ) ⟶ 𝟭 (CochainComplex C ℤ) :=
    { app := fun A => { f := fun i => ε.app (A.X i), comm' := fun i j _ => (ε.naturality _).symm }
      naturality := fun A B g => HomologicalComplex.hom_ext _ _ fun i => ε.naturality (g.f i) }
  let W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
  let σ : 𝟭 (DerivedCategory C) ⟶ 𝟭 (DerivedCategory C) :=
    Localization.liftNatTrans Q W Q Q (𝟭 _) (𝟭 _) (Functor.whiskerRight τ Q)
  have hσ : ∀ A, σ.app (Q.obj A) = Q.map (τ.app A) := fun A => by
    simp [σ, Localization.liftNatTrans_app, Localization.Lifting.iso]
  have hK' : τ.app K = 0 := HomologicalComplex.hom_ext _ _ hK
  have hL' : τ.app L = 𝟙 L := HomologicalComplex.hom_ext _ _ hL
  have h := σ.naturality f
  rw [hσ, hσ, hK', hL'] at h
  replace h : f ≫ Q.map (𝟙 L) = Q.map (0 : K ⟶ K) ≫ f := h
  simpa using h

end DerivedCategory
