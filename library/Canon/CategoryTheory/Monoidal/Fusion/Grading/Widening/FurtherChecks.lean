import Canon.CategoryTheory.Monoidal.Fusion.Grading.Sanity

universe w w' v u

namespace CategoryTheory.GradingFurtherChecks

open CategoryTheory MonoidalCategory Limits ObjectProperty

attribute [local instance] Abelian.hasFiniteBiproducts

section Serre

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A Serre class is closed under binary products (they are biproducts, hence extensions).
Catalogue: qt-def-nilpotent-tensor-category. -/
theorem isClosedUnderBinaryProducts_of_isSerreClass (P : ObjectProperty C) [P.IsSerreClass] :
    P.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    let e : X ≅ h.diag.obj ⟨WalkingPair.left⟩ ⊞ h.diag.obj ⟨WalkingPair.right⟩ :=
      h.isLimit.conePointUniqueUpToIso (limit.isLimit _) ≪≫
        HasLimit.isoOfNatIso (diagramIsoPair h.diag) ≪≫ (biprod.isoProd _ _).symm
    exact P.prop_of_iso e.symm (P.prop_biprod (h.prop_diag_obj _) (h.prop_diag_obj _))

/-- A Serre class is closed under finite biproducts.
Catalogue: qt-def-nilpotent-tensor-category. -/
theorem prop_biproduct_of_isSerreClass (P : ObjectProperty C) [P.IsSerreClass] {n : ℕ}
    (f : Fin n → C) (h : ∀ i, P (f i)) : P (⨁ f) := by
  have := isClosedUnderBinaryProducts_of_isSerreClass P
  have : P.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'
  exact P.prop_of_iso (biproduct.isoProduct f).symm (P.prop_product h)

end Serre

section Tensor

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

variable [RightRigidCategory C] [LeftRigidCategory C]

/-- In a category in which every object is a finite biproduct of simple objects and `𝟙` is
simple, a tensor Serre subcategory `P` has all its simple objects `≅ 𝟙` if and only if `P` is
exactly the class of finite biproducts of copies of `𝟙` (`P = Vec`).
Catalogue: qt-def-nilpotent-tensor-category. -/
theorem forall_simple_iso_unit_iff_sums_of_unit [Simple (𝟙_ C)]
    (hss : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S))
    (P : ObjectProperty C) [P.IsTensorSerreClass] :
    (∀ X : C, P X → Simple X → Nonempty (X ≅ 𝟙_ C)) ↔
      ∀ X : C, P X ↔ ∃ n : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin n => 𝟙_ C) := by
  constructor
  · intro h X
    constructor
    · intro hX
      obtain ⟨n, S, hS, ⟨e⟩⟩ := hss X
      refine ⟨n, ⟨e ≪≫ biproduct.mapIso fun i => (h (S i) ?_ (hS i)).some⟩⟩
      exact P.prop_of_mono (biproduct.ι S i ≫ e.inv) hX
    · rintro ⟨n, ⟨e⟩⟩
      exact P.prop_of_iso e.symm (prop_biproduct_of_isSerreClass P _ fun _ => P.prop_unit)
  · intro h X hX hs
    have := hs
    obtain ⟨n, ⟨e⟩⟩ := (h X).1 hX
    cases n with
    | zero =>
      have hZ : IsZero (⨁ fun _ : Fin 0 => 𝟙_ C) :=
        (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => Fin.elim0 j)
      exact absurd (hZ.of_iso e) (Simple.not_isZero X)
    | succ n =>
      let f : 𝟙_ C ⟶ X := biproduct.ι (fun _ : Fin (n + 1) => 𝟙_ C) 0 ≫ e.inv
      have hf : f ≠ 0 := fun h0 => by
        have : Mono (0 : 𝟙_ C ⟶ X) := h0 ▸ inferInstance
        exact Simple.not_isZero (𝟙_ C) (IsZero.of_mono_zero _ X)
      have := isIso_of_mono_of_nonzero hf
      exact ⟨(asIso f).symm⟩

end Tensor

end CategoryTheory.GradingFurtherChecks
