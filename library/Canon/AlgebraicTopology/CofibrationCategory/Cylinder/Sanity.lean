import Canon.AlgebraicTopology.CofibrationCategory.Cylinder

universe v u

open CategoryTheory Limits

namespace HomotopicalAlgebra

/-- In a model category, an object fibrant in Mathlib's sense (`⊤` is reached by a fibration)
is fibrant in Schwede's sense: it has extensions along acyclic cofibrations.
Catalogue: ht-def-fibrant-object-3. -/
theorem hasTrivialCofibrationExtensions_of_isFibrant {C : Type u} [Category.{v} C]
    [ModelCategory C] (Z : C) [IsFibrant Z] : HasTrivialCofibrationExtensions Z :=
  fun _ Y j hj f ↦ by
    have : Cofibration j := (cofibration_iff j).2 hj.1
    have : WeakEquivalence j := (weakEquivalence_iff j).2 hj.2
    have sq : CommSq f j (terminal.from Z) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩

/-- A model category in which every object is cofibrant, with its cofibrations and weak
equivalences, is a cofibration category in Schwede's sense.
Catalogue: ht-def-cofibration-category-2. -/
theorem schwedeCofibrationCategory_of_modelCategory (C : Type u) [Category.{v} C]
    [ModelCategory C] [∀ X : C, IsCofibrant X] : SchwedeCofibrationCategory C where
  isomorphisms_le_cofibrations _ _ f (_ : IsIso f) := mem_cofibrations f
  isomorphisms_le_weakEquivalences _ _ f (_ : IsIso f) := mem_weakEquivalences f
  isStableUnderComposition_cofibrations := inferInstance
  isCofibrant _ := inferInstance
  twoOutOfThree := inferInstance
  hasPushout _ _ _ := inferInstance
  isStableUnderCobaseChange_cofibrations := inferInstance
  isStableUnderCobaseChange_trivialCofibrations := inferInstance
  hasFactorization := ⟨fun f ↦
    let h := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C) f
    ⟨{ Z := h.Z, i := h.i, p := h.p, fac := h.fac, hi := h.hi, hp := h.hp.2 }⟩⟩
  exists_fibrantReplacement A := by
    let h := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
      (terminal.from A)
    have : Fibration (terminal.from h.Z) := by
      rw [terminal.hom_ext (terminal.from h.Z) h.p]
      infer_instance
    exact ⟨h.Z, h.i, h.hi, hasTrivialCofibrationExtensions_of_isFibrant h.Z⟩

section

variable {C : Type u} [Category.{v} C] [CategoryWithWeakEquivalences C]
  [CategoryWithCofibrations C] [HasInitial C]

/-- A Schwede cofibration category is a cofibration category in the (Cisinski) sense of
`CofibrationCategory`: identities are cofibrations and weak equivalences because isomorphisms are.
Catalogue: ht-def-cofibration-category-2. -/
theorem SchwedeCofibrationCategory.cofibrationCategory (h : SchwedeCofibrationCategory C) :
    CofibrationCategory C where
  isMultiplicative_weakEquivalences :=
    { id_mem := fun X ↦ h.isomorphisms_le_weakEquivalences _
        (MorphismProperty.isomorphisms.infer_property (𝟙 X))
      comp_mem := fun f g hf hg ↦ h.twoOutOfThree.comp_mem f g hf hg }
  twoOutOfThree := h.twoOutOfThree
  isMultiplicative_cofibrations :=
    { id_mem := fun X ↦ h.isomorphisms_le_cofibrations _
        (MorphismProperty.isomorphisms.infer_property (𝟙 X))
      comp_mem := fun f g hf hg ↦ h.isStableUnderComposition_cofibrations.comp_mem f g hf hg }
  hasPushout i v _ _ _ hi := h.hasPushout i v hi
  cofibrations_inr sq _ _ _ hi := h.isStableUnderCobaseChange_cofibrations.of_isPushout sq.flip hi
  weakEquivalences_inr sq _ _ _ hi :=
    (h.isStableUnderCobaseChange_trivialCofibrations.of_isPushout sq.flip hi).2
  factorization f _ :=
    let d := (h.hasFactorization.nonempty_mapFactorizationData f).some
    ⟨d.Z, d.i, d.p, d.hi, d.hp, d.fac⟩

/-- If the cofibrations are exactly the isomorphisms, a category with an object `X` for which
`∅ ⟶ X` is not an isomorphism is not a Schwede cofibration category, even if every map is a weak
equivalence: (C1) asks every object to be cofibrant.
Catalogue: ht-def-cofibration-category-2. -/
theorem not_schwedeCofibrationCategory_of_cofibrations_eq_isomorphisms
    (hc : cofibrations C = MorphismProperty.isomorphisms C) (_hw : weakEquivalences C = ⊤)
    (X : C) (hX : ¬ IsIso (initial.to X)) : ¬ SchwedeCofibrationCategory C := fun h ↦ by
  have := (h.isCofibrant X).mem
  rw [hc] at this
  exact hX this

end

/-- The poset `ℕ`, in which every map is a cofibration and a weak equivalence, satisfies (C1)–(C4)
but has no fibrant object (`n` would receive a map from `n + 1`), so it is not a Schwede
cofibration category: (C5) fails.
Catalogue: ht-def-cofibration-category-2. -/
theorem not_schwedeCofibrationCategory_nat [CategoryWithWeakEquivalences ℕ]
    [CategoryWithCofibrations ℕ] [HasInitial ℕ] (hc : cofibrations ℕ = ⊤)
    (hw : weakEquivalences ℕ = ⊤) : ¬ SchwedeCofibrationCategory ℕ := fun h ↦ by
  obtain ⟨B, -, -, hB⟩ := h.exists_fibrantReplacement 0
  obtain ⟨g, -⟩ := hB (homOfLE (Nat.le_succ B))
    (by rw [trivialCofibrations, hc, hw]; trivial) (𝟙 B)
  have := leOfHom g
  omega

namespace CylinderData

variable {C : Type u} [Category.{v} C] (c : CylinderData C)

/-- Swapping the two ends of an EKMM cylinder object gives a cylinder object: both orders
`(i₁, i₂)` and `(i₂, i₁)` are allowed.
Catalogue: ht-def-cylinder-object-3. -/
theorem IsCylinderObject.symm {X : C} {P : Precylinder X} (h : c.IsCylinderObject P) :
    c.IsCylinderObject P.symm := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- An EKMM cylinder object is a generalized cylinder object (agreement with the earlier
`IsGeneralizedCylinder`, whose one-piece case is the cylinder up to isomorphism).
Catalogue: ht-def-cylinder-object-3. -/
theorem IsCylinderObject.isGeneralizedCylinder {X : C} {P : Precylinder X}
    (h : c.IsCylinderObject P) : c.IsGeneralizedCylinder P := by
  rcases h with rfl | rfl
  · exact .cylinder (Iso.refl _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _)
  · exact .cylinderSymm (Iso.refl _) (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _)

/-- If the two inclusions `i₁, i₂ : X ⟶ IX` differ, the quadruple `(IX, i₁, i₁, p)` using the
first inclusion twice is not a cylinder object of `X`.
Catalogue: ht-def-cylinder-object-3. -/
theorem not_isCylinderObject_i₁_i₁ {X : C} (hX : c.i₁.app X ≠ c.i₂.app X) :
    ¬ c.IsCylinderObject
      { I := c.I.obj X, i₀ := c.i₁.app X, i₁ := c.i₁.app X, π := c.p.app X,
        i₀_π := c.i₁_p X, i₁_π := c.i₁_p X } := by
  rintro (h | h)
  · exact hX (eq_of_heq (congr_arg_heq Precylinder.i₁ h))
  · exact hX (eq_of_heq (congr_arg_heq Precylinder.i₀ h))

end CylinderData

end HomotopicalAlgebra
