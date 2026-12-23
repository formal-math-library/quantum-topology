import Canon.CategoryTheory.Monoidal.Fusion.Centralizer

noncomputable section

universe w v u

namespace CategoryTheory

namespace BraidedCategory

open MonoidalCategory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

section Pairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- In an exact pairing `(Y, Z)` the coevaluation `𝟙 → Y ⊗ Z` is nonzero when `Y` is nonzero. -/
theorem coevaluation_ne_zero {Y Z : C} [ExactPairing Y Z] (hY : 𝟙 Y ≠ 0) : η_ Y Z ≠ 0 := by
  intro h0
  apply hY
  have e := ExactPairing.evaluation_coevaluation Y Z
  rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at e
  have := congrArg (fun g => (λ_ Y).inv ≫ g ≫ (ρ_ Y).hom) e
  simpa using this.symm

/-- In an exact pairing `(Y, Z)` the dual `Z` is nonzero when `Y` is nonzero. -/
theorem id_ne_zero_of_exactPairing {Y Z : C} [ExactPairing Y Z] (hY : 𝟙 Y ≠ 0) : 𝟙 Z ≠ 0 := by
  intro hZ
  apply hY
  have hε : ε_ Y Z = 0 := by
    rw [← Category.id_comp (ε_ Y Z), ← id_whiskerRight, hZ,
      MonoidalPreadditive.zero_whiskerRight, zero_comp]
  have e := ExactPairing.evaluation_coevaluation Y Z
  rw [hε, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at e
  have := congrArg (fun g => (λ_ Y).inv ≫ g ≫ (ρ_ Y).hom) e
  simpa using this.symm

end Pairing

section Scalars

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An endomorphism of an absolutely simple object is its scalar times the identity. -/
theorem scalar_smul_id' {X : C} [IsAbsolutelySimple k X] (f : X ⟶ X) :
    IsAbsolutelySimple.scalar k f • 𝟙 X = f := by
  have h : algebraMap k (End X) (IsAbsolutelySimple.scalar k f) = f := by
    unfold IsAbsolutelySimple.scalar
    generalize_proofs hs
    exact Classical.choose_spec hs
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact h

/-- The scalar of a nonzero endomorphism of an absolutely simple object is nonzero. -/
theorem scalar_ne_zero {X : C} [IsAbsolutelySimple k X] {f : X ⟶ X} (hf : f ≠ 0) :
    IsAbsolutelySimple.scalar k f ≠ 0 := by
  intro h0
  apply hf
  rw [← scalar_smul_id' (k := k) f, h0, zero_smul]

end Scalars

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- In a multifusion category with simple unit, a nonzero morphism `𝟙 → Y` has a retraction:
it is a split monomorphism. -/
theorem exists_retraction_of_ne_zero (h : IsMultifusionCategory k C) [Simple (𝟙_ C)] {Y : C}
    (f : 𝟙_ C ⟶ Y) (hf : f ≠ 0) : ∃ r : Y ⟶ 𝟙_ C, f ≫ r = 𝟙 _ := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := h.exists_iso_biproduct_simple Y
  by_contra hr
  apply hf
  rw [← cancel_mono e.hom, zero_comp]
  apply biproduct.hom_ext
  intro i
  rw [Category.assoc, zero_comp]
  by_contra hi
  have := hS i
  have := isIso_of_hom_simple hi
  have hinv : (f ≫ e.hom ≫ biproduct.π S i) ≫ inv (f ≫ e.hom ≫ biproduct.π S i) = 𝟙 _ :=
    IsIso.hom_inv_id _
  exact hr ⟨e.hom ≫ biproduct.π S i ≫ inv (f ≫ e.hom ≫ biproduct.π S i), by
    simpa only [Category.assoc] using hinv⟩

variable [IsAbsolutelySimple k (𝟙_ C)] (ψ : DoubleDualIso C)

/-- In a fusion category, the dimension `d₊(X) = Tr₊(id_X)` of an absolutely simple object is
nonzero, for every choice `ψ : X ≅ X**`.
Catalogue: qt-def-s-tilde-matrix. -/
theorem dimPlus_ne_zero (h : IsFusionCategory k C) (X : C) [IsAbsolutelySimple k X] :
    ψ.dimPlus X ≠ 0 := by
  intro h0
  obtain ⟨r, hr⟩ := exists_retraction_of_ne_zero h.toIsMultifusionCategory (η_ X Xᘁ)
    (coevaluation_ne_zero (id_nonzero X))
  set g := tensorRightHomEquiv X Xᘁ (Xᘁ)ᘁ (𝟙_ C) r with hg
  set c := IsAbsolutelySimple.scalar k (g ≫ (λ_ _).hom ≫ (ψ.iso X).inv) with hc
  have hgc : g = c • ((ψ.iso X).hom ≫ (λ_ _).inv) := by
    rw [← Category.id_comp ((ψ.iso X).hom ≫ _), ← Linear.smul_comp, hc, scalar_smul_id']
    simp
  have hrg : r = (tensorRightHomEquiv X Xᘁ (Xᘁ)ᘁ (𝟙_ C)).symm g := by simp [hg]
  have key : η_ X Xᘁ ≫ (tensorRightHomEquiv X Xᘁ (Xᘁ)ᘁ (𝟙_ C)).symm
      ((ψ.iso X).hom ≫ (λ_ _).inv) = ψ.dimPlus X := by
    simp [tensorRightHomEquiv, DoubleDualIso.dimPlus, DoubleDualIso.tracePlus]
    rw [← unitors_equal, Iso.inv_hom_id, Category.comp_id]
  apply id_nonzero (𝟙_ C)
  rw [← hr, hrg, hgc]
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk] at key ⊢
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, key, h0, smul_zero]

/-- In a fusion category, the dimension `d₋(X) = Tr₋(id_X)` of an absolutely simple object is
nonzero, for every choice `ψ : X ≅ X**`.
Catalogue: qt-def-s-tilde-matrix. -/
theorem dimMinus_ne_zero (h : IsFusionCategory k C) (X : C) [IsAbsolutelySimple k X] :
    ψ.dimMinus X ≠ 0 := by
  intro h0
  obtain ⟨r, hr⟩ := exists_retraction_of_ne_zero h.toIsMultifusionCategory (η_ Xᘁ (Xᘁ)ᘁ)
    (coevaluation_ne_zero (id_ne_zero_of_exactPairing (Y := X) (id_nonzero X)))
  set g := tensorLeftHomEquiv (Xᘁ)ᘁ X Xᘁ (𝟙_ C) r with hg
  set c := IsAbsolutelySimple.scalar k ((ψ.iso X).hom ≫ g ≫ (ρ_ _).hom) with hc
  have hgc : g = c • ((ψ.iso X).inv ≫ (ρ_ _).inv) := by
    rw [show c • ((ψ.iso X).inv ≫ (ρ_ X).inv) = (ψ.iso X).inv ≫ (c • 𝟙 X) ≫ (ρ_ X).inv by simp,
      hc, scalar_smul_id']
    simp
  have hrg : r = (tensorLeftHomEquiv (Xᘁ)ᘁ X Xᘁ (𝟙_ C)).symm g := by simp [hg]
  have key : η_ Xᘁ (Xᘁ)ᘁ ≫ (tensorLeftHomEquiv (Xᘁ)ᘁ X Xᘁ (𝟙_ C)).symm
      ((ψ.iso X).inv ≫ (ρ_ _).inv) = ψ.dimMinus X := by
    simp [tensorLeftHomEquiv, DoubleDualIso.dimMinus, DoubleDualIso.traceMinus, unitors_equal]
  apply id_nonzero (𝟙_ C)
  rw [← hr, hrg, hgc]
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk] at key ⊢
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, key, h0, smul_zero]

/-- In a fusion category whose simple objects are all absolutely simple, the denominator
`d₋(X) d₊(Y)` of the `S̃`-matrix entry `s̃_XY` is nonzero for all simple classes `X`, `Y` and every
choice `ψ : X ≅ X**`.
Catalogue: qt-def-s-tilde-matrix. -/
theorem scalar_dimMinus_mul_scalar_dimPlus_ne_zero (h : IsFusionCategory k C)
    (hs : ∀ X : C, Simple X → IsAbsolutelySimple k X) (i j : SimpleClass C) :
    IsAbsolutelySimple.scalar k (ψ.dimMinus i.1.out) *
      IsAbsolutelySimple.scalar k (ψ.dimPlus j.1.out) ≠ 0 := by
  have := hs _ i.2
  have := hs _ j.2
  exact mul_ne_zero (scalar_ne_zero (dimMinus_ne_zero ψ h _))
    (scalar_ne_zero (dimPlus_ne_zero ψ h _))

end BraidedCategory

end CategoryTheory
