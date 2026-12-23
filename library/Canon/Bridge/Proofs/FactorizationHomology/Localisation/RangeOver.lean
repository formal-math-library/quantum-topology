/-
Left Kan extensions pulled back along monomorphisms of underlying ∞-categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.OverIso

/-!
# The part over an object along a monomorphism

When a monomorphism of underlying ∞-categories matches two simplicial subsets and the
tautological cocone over the image of an object stays in its image, the part over the object is
the part over its image: a left Kan extension there pulls back to one at the object.

* `isLeftKanExtendedAt_of_range`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

variable {P P' V : SSet.{u}} {p : P ⟶ NFin.{u}} {p' : P' ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}
  {D : P.Subcomplex} {D' : P'.Subcomplex}
  (φ : (underlying p : SSet.{u}) ⟶ (underlying p' : SSet.{u})) [Mono φ]
  (hD : ∀ (Δ : SimplexCategoryᵒᵖ) (y : (underlying p : SSet.{u}).obj Δ),
    (φ.app Δ y).1 ∈ D'.obj Δ ↔ y.1 ∈ D.obj Δ)
  (m : (underlying p : SSet.{u}) _⦋0⦌)

include hD in
/-- A left Kan extension at the image of an object, whose tautological cocone stays in the image of
a monomorphism, pulls back along it to a left Kan extension at the object. -/
theorem isLeftKanExtendedAt_of_range
    (hr : Subcomplex.range (subcomplexOverCocone p' D' (φ.app _ m)) ≤ Subcomplex.range φ)
    {F : P' ⟶ V} {F₀ : P ⟶ V}
    (hF : (underlying p).ι ≫ F₀ = φ ≫ (underlying p').ι ≫ F)
    (h : IsLeftKanExtendedAt q p' D' F (φ.app _ m)) : IsLeftKanExtendedAt q p D F₀ m := by
  let c : (subcomplexOver p' D' (φ.app _ m) : SSet.{u}) ⊗ Δ[1] ⟶ (underlying p : SSet.{u}) :=
    Subcomplex.lift _ hr ≫ inv (Subcomplex.toRange φ)
  have hc : c ≫ φ = subcomplexOverCocone p' D' (φ.app _ m) := by
    conv_lhs => arg 2; rw [← Subcomplex.toRange_ι φ]
    rw [Category.assoc, IsIso.inv_hom_id_assoc, Subcomplex.lift_ι]
  have hc₁ : ι₁ ≫ c = const m := by
    rw [← cancel_mono φ, Category.assoc, hc, ι₁_subcomplexOverCocone, const_comp]
  let t : (subcomplexOver p' D' (φ.app _ m) : SSet.{u}) ⟶ (subcomplexOver p D m : SSet.{u}) :=
    Subcomplex.lift (altSliceOver.liftCocone c hc₁) (by
      rintro Δ - ⟨z, rfl⟩
      refine (hD Δ _).1 (Set.mem_of_eq_of_mem ?_ z.2)
      exact congrArg (fun f : (subcomplexOver p' D' (φ.app _ m) : SSet.{u}) ⟶
        (underlying p' : SSet.{u}) => (f.app Δ z).1) (show
          (altSliceOver.liftCocone c hc₁ ≫ altSliceOver.forget _) ≫ φ =
            (subcomplexOver p' D' (φ.app _ m)).ι ≫ altSliceOver.forget _ by
          rw [altSliceOver.liftCocone_forget, Category.assoc, hc, ι₀_subcomplexOverCocone]))
  let s : (subcomplexOver p D m : SSet.{u}) ⟶ (subcomplexOver p' D' (φ.app _ m) : SSet.{u}) :=
    Subcomplex.lift ((subcomplexOver p D m).ι ≫ overSliceMap φ m) (by
      rintro Δ - ⟨z, rfl⟩
      exact (overSliceMap_mem_subcomplexOver φ hD m z.1).2 z.2)
  have ht : (t ▷ Δ[1]) ≫ subcomplexOverCocone p D m = c := by
    unfold subcomplexOverCocone
    rw [← MonoidalCategory.comp_whiskerRight_assoc]
    exact altSliceOver.liftCocone_cocone c hc₁
  have hs : (s ▷ Δ[1]) ≫ subcomplexOverCocone p' D' (φ.app _ m) =
      subcomplexOverCocone p D m ≫ φ := by
    unfold subcomplexOverCocone
    rw [Category.assoc, ← overSliceMap_cocone, ← MonoidalCategory.comp_whiskerRight_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc]
    rfl
  let e : (subcomplexOver p D m : SSet.{u}) ≅ (subcomplexOver p' D' (φ.app _ m) : SSet.{u}) :=
    { hom := s
      inv := t
      hom_inv_id := by
        rw [← cancel_mono (subcomplexOver p D m).ι, Category.id_comp]
        refine altSliceOver.hom_ext_cocone ?_
        rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc]
        change _ ≫ _ ≫ subcomplexOverCocone p D m = subcomplexOverCocone p D m
        rw [ht, ← cancel_mono φ, Category.assoc, hc, hs]
      inv_hom_id := by
        rw [← cancel_mono (subcomplexOver p' D' (φ.app _ m)).ι, Category.id_comp]
        refine altSliceOver.hom_ext_cocone ?_
        rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc]
        change _ ≫ _ ≫ subcomplexOverCocone p' D' (φ.app _ m) =
          subcomplexOverCocone p' D' (φ.app _ m)
        rw [hs, ← Category.assoc, ht, hc] }
  obtain ⟨g, y, hg, hy, hcol⟩ := h
  refine ⟨(e.hom ▷ Δ[1]) ≫ g, y, ?_, hy.trans ?_, hcol.iso_comp e⟩
  · rw [Category.assoc, hg, ← Category.assoc, hs, Category.assoc, ← hF]
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) m).symm

end FactorizationHomology.Bridge

end
