import Canon.CategoryTheory.Triangulated.Octahedron

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

namespace Pretriangulated

/-- The zero object is a cone of an identity morphism.
Catalogue: rt-def-mapping-cone. -/
theorem isCone_id_zero (X : C) : IsCone (𝟙 X) (0 : C) :=
  ⟨0, 0, contractible_distinguished X⟩

/-- Every cone of an identity morphism is a zero object.
Catalogue: rt-def-mapping-cone. -/
theorem isZero_of_isCone_id {X Z : C} (hZ : IsCone (𝟙 X) Z) : IsZero Z := by
  obtain ⟨g, h, hT⟩ := hZ
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).2 (inferInstanceAs (IsIso (𝟙 X)))

/-- The shift `X⟦1⟧` is a cone of the zero morphism `X ⟶ 0`.
Catalogue: rt-def-mapping-cone. -/
theorem isCone_toZero_shift (X : C) : IsCone (0 : X ⟶ 0) (X⟦(1 : ℤ)⟧) :=
  ⟨0, 𝟙 _, contractible_distinguished₂ X⟩

end Pretriangulated

namespace Triangulated.Octahedron

variable {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
  {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} {comm : u₁₂ ≫ u₂₃ = u₁₃}
  {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C}
  {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧} {h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C}
  {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C}

/-- In the hexagonal chain `(X,Z,Y') ⟶ (Y,Z,X') ⟶ (Z',Y',X')`, the first component
`X ⟶ Y ⟶ Z'` of the composite vanishes.
Catalogue: rt-not-hexagonal-rewriting-octahedron-diagram. -/
theorem triangleMorphism₂_comp_triangleMorphism₃_hom₁ (h : Octahedron comm h₁₂ h₂₃ h₁₃) :
    (h.triangleMorphism₂ ≫ h.triangleMorphism₃).hom₁ = 0 := by
  rw [Pretriangulated.comp_hom₁]
  exact comp_distTriang_mor_zero₁₂ _ h₁₂

/-- Degenerate case `X = 0`: the maps `Y ⟶ Z'` and `Z ⟶ Y'` are isomorphisms, so the third
hexagon morphism `h.triangleMorphism₃` is an isomorphism of triangles.
Catalogue: rt-not-hexagonal-rewriting-octahedron-diagram. -/
theorem isIso_triangleMorphism₃_of_isZero (h : Octahedron comm h₁₂ h₂₃ h₁₃) (hX : IsZero X₁) :
    IsIso h.triangleMorphism₃ := by
  have e₁ : IsIso v₁₂ := (Triangle.isZero₁_iff_isIso₂ _ h₁₂).1 hX
  have e₂ : IsIso v₁₃ := (Triangle.isZero₁_iff_isIso₂ _ h₁₃).1 hX
  exact Triangle.isIso_of_isIsos _ e₁ e₂ (IsIso.id _)

end Triangulated.Octahedron

namespace Triangulated.IntervalDiagram

/-- For `N = 1` there are no intervals `I` with `0 < #I < N`.
Catalogue: rt-def-n-term-generalization-triangle-octahedron-diagrams. -/
theorem isEmpty_index_one : IsEmpty (Index 1) :=
  ⟨fun I => by have := I.2; omega⟩

variable (C) in
/-- The zero diagram is an N-term diagram for every `N`: the axioms are consistent.
Catalogue: rt-def-n-term-generalization-triangle-octahedron-diagrams. -/
theorem nonempty (N : ℕ) : Nonempty (IntervalDiagram C N) :=
  ⟨{ obj := fun _ => 0
     map := fun _ _ _ => 0
     map_id := fun _ => (isZero_zero C).eq_of_src _ _
     map_comp := fun _ _ _ _ _ => (isZero_zero C).eq_of_src _ _
     map_eq_zero := fun _ _ _ _ => rfl
     shiftIso := fun _ =>
       (isZero_zero C).iso ((shiftFunctor C (1 : ℤ)).map_isZero (isZero_zero C))
     shiftIso_comm := fun _ _ _ => (isZero_zero C).eq_of_src _ _
     distinguished := fun _ _ _ _ _ _ =>
       isomorphic_distinguished _ (contractible_distinguished (0 : C)) _
         (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
           ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _)
           ((isZero_zero C).eq_of_src _ _)) }⟩

/-- For `a < b < c < a + N`, the map `K([a,c[) ⟶ K([b,a+N[)` vanishes: it is the composite of
two consecutive maps of the distinguished triangle (d), up to the isomorphism (c).
Catalogue: rt-def-n-term-generalization-triangle-octahedron-diagrams. -/
theorem map_star_eq_zero {N : ℕ} (D : IntervalDiagram C N) (a b c : ℤ) (hab : a < b)
    (hbc : b < c) (hca : c < a + N) :
    D.map ⟨(a, c), by omega, hca⟩ (Index.star ⟨(a, b), hab, by omega⟩) ⟨hab.le, hca.le⟩ = 0 := by
  have h := comp_distTriang_mor_zero₂₃ _ (D.distinguished a b c hab hbc hca)
  simp only [Triangle.mk_mor₂, Triangle.mk_mor₃] at h
  have h₂ := D.map_comp ⟨(a, c), by omega, hca⟩ ⟨(b, c), hbc, by omega⟩
    (Index.star ⟨(a, b), hab, by omega⟩) ⟨hab.le, le_rfl⟩ ⟨le_rfl, hca.le⟩
  refine (cancel_mono (D.shiftIso ⟨(a, b), hab, by omega⟩).hom).1 ?_
  exact ((congrArg (· ≫ (D.shiftIso ⟨(a, b), hab, by omega⟩).hom) h₂.symm).trans
    (Category.assoc _ _ _)).trans (h.trans zero_comp.symm)

end Triangulated.IntervalDiagram

end CategoryTheory
