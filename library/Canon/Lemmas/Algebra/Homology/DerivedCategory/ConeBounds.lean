import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure

/-!
# Cohomological bounds of mapping cones

The cone of a map into an acyclic complex is the shift of the source in the derived category, so
its bounds are those of the source moved by one.  In a Grothendieck abelian category every
K-injective complex receives a map from a K-injective complex of injectives with cohomology in
degrees at most `n₀` whose cone has cohomology in degrees at least `n₀ + 1`.

## Main results

* `CochainComplex.isLE_mappingCone_iff_of_acyclic`, `CochainComplex.isGE_mappingCone_iff_of_acyclic`
* `CochainComplex.exists_truncation_mappingCone`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Pretriangulated DerivedCategory

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] HasDerivedCategory.standard

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L)

/-- The cone of a map into an acyclic complex is the shifted source in the derived category. -/
theorem nonempty_iso_mappingCone_of_acyclic (hL : ∀ i, L.ExactAt i) :
    Nonempty (Q.obj (mappingCone φ) ≅ (Q.obj K)⟦(1 : ℤ)⟧) := by
  have hz : IsZero (Q.obj L) := isZero_of_forall_isGE _ fun n =>
    (isGE_Q_obj_iff L n).2 ((isGE_iff L n).2 fun i _ => hL i)
  have := (Triangle.isZero₂_iff_isIso₃ _ (mappingCone_triangle_distinguished φ)).1 hz
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- The cone of a map into an acyclic complex has cohomology up to one degree lower than the
source. -/
theorem isLE_mappingCone_iff_of_acyclic (hL : ∀ i, L.ExactAt i) {m n : ℤ} (h : m + 1 = n) :
    (mappingCone φ).IsLE m ↔ K.IsLE n := by
  obtain ⟨e⟩ := nonempty_iso_mappingCone_of_acyclic φ hL
  rw [← isLE_Q_obj_iff, ← isLE_Q_obj_iff]
  exact ⟨fun hc => (DerivedCategory.TStructure.t.isLE_shift_iff (Q.obj K) n 1 m (by omega)).1
      (DerivedCategory.TStructure.t.isLE_of_iso e m),
    fun hK => have := DerivedCategory.TStructure.t.isLE_shift (Q.obj K) n 1 m (by omega)
      DerivedCategory.TStructure.t.isLE_of_iso e.symm m⟩

/-- The cone of a map into an acyclic complex has cohomology from one degree lower than the
source. -/
theorem isGE_mappingCone_iff_of_acyclic (hL : ∀ i, L.ExactAt i) {m n : ℤ} (h : m + 1 = n) :
    (mappingCone φ).IsGE m ↔ K.IsGE n := by
  obtain ⟨e⟩ := nonempty_iso_mappingCone_of_acyclic φ hL
  rw [← isGE_Q_obj_iff, ← isGE_Q_obj_iff]
  exact ⟨fun hc => (DerivedCategory.TStructure.t.isGE_shift_iff (Q.obj K) n 1 m (by omega)).1
      (DerivedCategory.TStructure.t.isGE_of_iso e m),
    fun hK => have := DerivedCategory.TStructure.t.isGE_shift (Q.obj K) n 1 m (by omega)
      DerivedCategory.TStructure.t.isGE_of_iso e.symm m⟩

/-- Replacing the source by an isomorphic complex keeps the lower bound of the cone. -/
theorem isGE_mappingCone_iso_comp {K' : CochainComplex C ℤ} (e : K' ≅ K) (n : ℤ)
    [(mappingCone φ).IsGE n] : (mappingCone (e.hom ≫ φ)).IsGE n := by
  let T := isoTriangleOfIso₁₂ (Q.mapTriangle.obj (mappingCone.triangle (e.hom ≫ φ)))
    (Q.mapTriangle.obj (mappingCone.triangle φ)) (mappingCone_triangle_distinguished _)
    (mappingCone_triangle_distinguished φ) (Q.mapIso e) (Iso.refl _)
    ((Category.comp_id _).trans (Q.map_comp _ _))
  rw [← isGE_Q_obj_iff]
  have : DerivedCategory.TStructure.t.IsGE (Triangle.π₃.obj
      (Q.mapTriangle.obj (mappingCone.triangle φ))) n :=
    (isGE_Q_obj_iff _ _).2 (inferInstanceAs ((mappingCone φ).IsGE n))
  exact DerivedCategory.TStructure.t.isGE_of_iso (Triangle.π₃.mapIso T).symm n

variable [IsGrothendieckAbelian.{w} C]

/-- A K-injective complex receives a map from a K-injective complex of injectives with
cohomology up to `n₀` whose cone has cohomology from `n₁ = n₀ + 1` on. -/
theorem exists_truncation_mappingCone (L : CochainComplex C ℤ) [L.IsKInjective] (n₀ n₁ : ℤ)
    (h : n₀ + 1 = n₁) :
    ∃ (K : CochainComplex C ℤ) (ψ : K ⟶ L), K.IsKInjective ∧ (∀ n, Injective (K.X n)) ∧
      K.IsLE n₀ ∧ (mappingCone ψ).IsGE n₁ := by
  obtain ⟨X, Y, hX, hY, f, g, δ', hT⟩ :=
    DerivedCategory.TStructure.t.exists_triangle (Q.obj L) n₀ n₁ h
  obtain ⟨K, hK, hK', ⟨e⟩⟩ := exists_fibrant_iso.{_, w} X
  obtain ⟨q, hq⟩ := (IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj K) L).surjective
      ((quotientCompQhIso C).hom.app K ≫ e.inv ≫ f ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective q
  have hψ : Q.map ψ = e.inv ≫ f := by
    have := hq =≫ (quotientCompQhIso C).hom.app L
    rw [quotientCompQhIso_hom_naturality] at this
    simp only [Category.assoc, Iso.inv_hom_id_app, cancel_epi] at this
    simpa using this
  refine ⟨K, ψ, hK, hK', ?_, ?_⟩
  · rw [← isLE_Q_obj_iff]
    have : DerivedCategory.TStructure.t.IsLE X n₀ := ⟨hX⟩
    exact DerivedCategory.TStructure.t.isLE_of_iso e n₀
  · rw [← isGE_Q_obj_iff]
    have : DerivedCategory.TStructure.t.IsGE Y n₁ := ⟨hY⟩
    let T := isoTriangleOfIso₁₂ (Q.mapTriangle.obj (mappingCone.triangle ψ)) (Triangle.mk f g δ')
      (mappingCone_triangle_distinguished ψ) hT e.symm (Iso.refl _)
      ((Category.comp_id _).trans hψ)
    have : DerivedCategory.TStructure.t.IsGE (Triangle.π₃.obj (Triangle.mk f g δ')) n₁ := this
    exact DerivedCategory.TStructure.t.isGE_of_iso (Triangle.π₃.mapIso T).symm n₁

end CochainComplex
