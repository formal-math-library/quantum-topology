import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.Coordinates
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# When coordinates give a closed immersion in projective space

For a proper scheme over `Spec A`, coordinates on affine opens whose ratios generate the functions
of each open over `A` define a closed immersion in projective space.
-/

open CategoryTheory MvPolynomial TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjectiveCoordinates

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} {n : ℕ} {s : Y ⟶ Spec (.of A)}

/-- The functions of a chart are pulled back from the chart of projective space when the ratios
generate them. -/
theorem app_surjective (D : ProjectiveCoordinates s n) (i : D.index)
    (hgen : Subring.closure (Set.range (baseHom s (D.chart i)) ∪ Set.range (D.ratio i)) = ⊤) :
    Function.Surjective (D.toProjectiveSpace.appLE
      (Proj.basicOpen (grading n A) (X (D.pivot i))) (D.chart i) (D.preimage_basicOpen i).ge) := by
  rw [← RingHom.range_eq_top, eq_top_iff, ← hgen, Subring.closure_le]
  rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
  · refine ⟨baseHom (projectiveSpaceToBase n A) _ a, ?_⟩
    rw [baseHom_comp, D.toProjectiveSpace_toBase]
  · exact ⟨coordinateRatio n A (D.pivot i) l, D.appLE_coordinateRatio i l⟩

/-- Coordinates on affine opens with generating ratios embed a proper scheme in projective
space. -/
theorem isClosedImmersion [IsProper s] (D : ProjectiveCoordinates s n)
    (haff : ∀ i, IsAffineOpen (D.chart i))
    (hgen : ∀ i, Subring.closure (Set.range (baseHom s (D.chart i)) ∪ Set.range (D.ratio i)) = ⊤) :
    IsClosedImmersion D.toProjectiveSpace := by
  let f := D.toProjectiveSpace
  have : IsProper (f ≫ projectiveSpaceToBase n A) := by
    rw [D.toProjectiveSpace_toBase]
    infer_instance
  have : IsProper f := IsProper.of_comp f (projectiveSpaceToBase n A)
  let C : (projectiveSpaceRing n A).Opens :=
    ⟨(Set.range f)ᶜ, f.isClosedMap.isClosed_range.isOpen_compl⟩
  let U : Option D.index → (projectiveSpaceRing n A).Opens := fun o =>
    o.elim C fun i => Proj.basicOpen (grading n A) (X (D.pivot i))
  have hU : iSup U = ⊤ := by
    refine top_le_iff.1 fun x _ => Opens.mem_iSup.2 ?_
    by_cases hx : x ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (Opens.mem_top y))
      exact ⟨some i, (D.preimage_basicOpen i).ge hi⟩
    · exact ⟨none, hx⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) U hU).2 fun o => ?_
  cases o with
  | none =>
    have : IsEmpty (f ⁻¹ᵁ U none).toScheme := ⟨fun y => y.2 ⟨y.1, rfl⟩⟩
    infer_instance
  | some i =>
    let V : (projectiveSpaceRing n A).Opens := Proj.basicOpen (grading n A) (X (D.pivot i))
    change IsClosedImmersion (f ∣_ V)
    have : IsAffine V := Proj.isAffineOpen_basicOpen (grading n A) _ (coordinate_mem n A _) one_pos
    have : IsAffine (f ⁻¹ᵁ V).toScheme := by
      have h := haff i
      rw [← D.preimage_basicOpen i] at h
      exact h
    refine IsClosedImmersion.of_surjective_of_isAffine _ ?_
    have hs : Function.Surjective (f.app V) := by
      have h := D.app_surjective i (hgen i)
      have he : f.app V = f.appLE V (D.chart i) (D.preimage_basicOpen i).ge ≫
          Y.presheaf.map (eqToHom (D.preimage_basicOpen i)).op := by
        rw [Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE]
      rw [he, CategoryTheory.hom_comp]
      exact (ConcreteCategory.bijective_of_isIso
        (Y.presheaf.map (eqToHom (D.preimage_basicOpen i)).op)).2.comp h
    have hall : ∀ W : (projectiveSpaceRing n A).Opens, W = V → ∀ (W' : Y.Opens) (e : f ⁻¹ᵁ W = W'),
        Function.Surjective (f.app W ≫ Y.presheaf.map (eqToHom e.symm).op) := by
      rintro W rfl W' rfl
      have he : f.app V ≫ Y.presheaf.map (eqToHom rfl).op = f.app V := by simp
      rw [he]
      exact hs
    rw [morphismRestrict_appTop]
    exact hall _ ((Scheme.Hom.image_top_eq_opensRange V.ι).trans V.opensRange_ι) _
      (image_morphismRestrict_preimage f V ⊤).symm

end AlgebraicGeometry.ProjectiveCoordinates
