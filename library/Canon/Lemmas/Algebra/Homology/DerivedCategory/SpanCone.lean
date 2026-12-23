import Canon.Lemmas.Algebra.Homology.DerivedCategory.ConeBounds

/-!
# The cone of a span with one zero foot

For a map `φ : X ⟶ Y` the double mapping cylinder of the span `Y ← X → 0` is the cone of the map
`X ⊞ X ⟶ X ⊞ Y` that sends the first summand to `φ` minus the identity and the second to minus
the identity.  In the derived category it is the cone of `φ`.

## Main results

* `CochainComplex.spanMap`, `CochainComplex.isIso_Q_map_spanSection`
-/

universe v u

open CategoryTheory CategoryTheory.Limits Pretriangulated DerivedCategory

noncomputable section

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : CochainComplex C ℤ} (φ : X ⟶ Y)

attribute [local instance] HasDerivedCategory.standard

/-- The map whose cone is the double mapping cylinder. -/
abbrev spanMap : (X ⊞ X : CochainComplex C ℤ) ⟶ X ⊞ Y :=
  biprod.desc (φ ≫ biprod.inr - biprod.inl) (-biprod.inl)

/-- The cone of the map as a subobject of the double mapping cylinder. -/
def spanSection : mappingCone φ ⟶ mappingCone (spanMap φ) :=
  mappingCone.map φ (spanMap φ) (biprod.inl - biprod.inr) biprod.inr
    (by simp [spanMap])

/-- The double mapping cylinder onto the cone of the map. -/
def spanProjection : mappingCone (spanMap φ) ⟶ mappingCone φ :=
  mappingCone.map (spanMap φ) φ (-biprod.snd) (biprod.desc φ (𝟙 Y))
    (by ext <;> simp [spanMap, Preadditive.sub_comp])

/-- The difference of the identity and the projection passes through the cone of an identity. -/
theorem exists_spanProjection_section :
    ∃ (p₀ : mappingCone (spanMap φ) ⟶ mappingCone (𝟙 X))
      (s₀ : mappingCone (𝟙 X) ⟶ mappingCone (spanMap φ)),
      spanProjection φ ≫ spanSection φ + p₀ ≫ s₀ = 𝟙 _ := by
  refine ⟨mappingCone.map (spanMap φ) (𝟙 X) (biprod.fst + biprod.snd) (-biprod.fst) ?_,
    mappingCone.map (𝟙 X) (spanMap φ) biprod.inl (φ ≫ biprod.inr - biprod.inl) ?_, ?_⟩
  · ext <;> simp [spanMap, Preadditive.sub_comp]
  · simp [spanMap]
  · have h₁ : (-biprod.snd : (X ⊞ X : CochainComplex C ℤ) ⟶ X) ≫ (biprod.inl - biprod.inr) +
        (biprod.fst + biprod.snd) ≫ biprod.inl = 𝟙 _ := by
      ext <;> simp [Preadditive.sub_comp]
    have h₂ : biprod.desc φ (𝟙 Y) ≫ biprod.inr +
        (-biprod.fst : (X ⊞ Y : CochainComplex C ℤ) ⟶ X) ≫ (φ ≫ biprod.inr - biprod.inl) =
          𝟙 _ := by
      ext <;> simp [Preadditive.comp_sub]
    rw [spanProjection, spanSection, ← mappingCone.map_comp, ← mappingCone.map_comp]
    ext n
    simp only [HomologicalComplex.add_f_apply, HomologicalComplex.id_f]
    rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
    have e₁ := HomologicalComplex.congr_hom h₁ (n + 1)
    have e₂ := HomologicalComplex.congr_hom h₂ n
    simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
      HomologicalComplex.id_f] at e₁ e₂
    constructor
    · have := e₁ =≫ (mappingCone.inl (spanMap φ)).v (n + 1) n (by omega)
      simpa [mappingCone.map, Preadditive.comp_sub, Preadditive.add_comp, Preadditive.sub_comp]
        using this
    · have := e₂ =≫ (mappingCone.inr (spanMap φ)).f n
      simpa [mappingCone.map, Preadditive.comp_sub, Preadditive.add_comp, Preadditive.sub_comp]
        using this

/-- The cone of the map is the double mapping cylinder in the derived category. -/
theorem isIso_Q_map_spanSection : IsIso (Q.map (spanSection φ)) := by
  have hz : IsZero (Q.obj (mappingCone (𝟙 X))) := by
    refine (Triangle.isZero₃_iff_isIso₁ _ (mappingCone_triangle_distinguished (𝟙 X))).2 ?_
    exact inferInstanceAs (IsIso (Q.map (𝟙 X)))
  refine ⟨Q.map (spanProjection φ), ?_, ?_⟩
  · rw [← Q.map_comp, spanSection, spanProjection, ← mappingCone.map_comp, ← Q.map_id]
    congr 1
    rw [← mappingCone.map_id φ]
    congr 1 <;> simp [Preadditive.sub_comp]
  · obtain ⟨p₀, s₀, h⟩ := exists_spanProjection_section φ
    rw [← Q.map_comp, ← Q.map_id, ← h, Q.map_add, Q.map_comp p₀, hz.eq_of_tgt (Q.map p₀) 0,
      Limits.zero_comp, add_zero]

/-- The double mapping cylinder has the cohomology of the cone. -/
theorem nonempty_homology_iso_spanMap (i : ℤ) :
    Nonempty ((mappingCone (spanMap φ)).homology i ≅ (mappingCone φ).homology i) := by
  have := isIso_Q_map_spanSection φ
  exact ⟨((homologyFunctorFactors C i).app _).symm ≪≫
    (homologyFunctor C i).mapIso (asIso (Q.map (spanSection φ))).symm ≪≫
      (homologyFunctorFactors C i).app _⟩

end CochainComplex

end
