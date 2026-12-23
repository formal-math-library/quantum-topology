import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.Comparison
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# The comparison of direct images on point objects

For a projection `p`, the map `M ⟶ p^! p_* M` is obtained from the counit of the diagonal at
`pr₁^! M` by applying `pr₂_*`. Formally: a counit `Δ_* Δ^! N ⟶ N` is non-zero wherever `Δ^! N` is;
a functor whose composite with a full functor `E` is faithful kills no non-zero map between
objects of the image of `E`; so the resulting map is non-zero at point objects, and so is its
transpose `p_! M ⟶ p_* M`, a map between objects with only scalar endomorphisms, hence invertible.

## Main results

* `CategoryTheory.Adjunction.diagonalUnit`: the map `𝟭 ⟶ G ⋙ R` of a diagonal.
* `CategoryTheory.Adjunction.diagonalUnit_app_ne_zero`
* `CategoryTheory.Adjunction.isIso_transposeUnit_app`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

open Category Limits

/-- A non-zero counit: the right adjoint does not kill the object. -/
theorem Adjunction.counit_app_ne_zero {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] [HasZeroMorphisms C] [HasZeroMorphisms D] {F : C ⥤ D} {R : D ⥤ C}
    [R.PreservesZeroMorphisms] (adj : F ⊣ R) {N : D} (hN : ¬ IsZero (R.obj N)) :
    adj.counit.app N ≠ 0 := fun h => hN <| (IsZero.iff_id_eq_zero _).2 <| by
  rw [← adj.right_triangle_components N, h, R.map_zero, comp_zero]

/-- A functor whose composite with a full functor `E` is faithful kills no non-zero map between
objects of the image of `E`. -/
theorem Functor.map_ne_zero_of_comp_faithful {B : Type u₁} [Category.{v₁} B] {C : Type u₂}
    [Category.{v₂} C] {D : Type u₃} [Category.{v₃} D] [HasZeroMorphisms B] [HasZeroMorphisms C]
    [HasZeroMorphisms D] (E : B ⥤ C) (P : C ⥤ D) [E.Full] [(E ⋙ P).Faithful]
    [E.PreservesZeroMorphisms] [P.PreservesZeroMorphisms] {A A' : B} {X Y : C}
    (a : E.obj A ≅ X) (b : E.obj A' ≅ Y) {g : X ⟶ Y} (hg : g ≠ 0) : P.map g ≠ 0 := fun h => by
  obtain ⟨g', hg'⟩ := E.map_surjective (a.hom ≫ g ≫ b.inv)
  have h0 : g' = 0 := (E ⋙ P).map_injective <| by
    rw [Functor.comp_map, hg', P.map_comp, P.map_comp, h, zero_comp, comp_zero,
      Functor.map_zero]
  refine hg ?_
  rw [h0, E.map_zero] at hg'
  rw [← cancel_epi a.hom, ← cancel_mono b.inv, comp_zero, zero_comp, assoc, ← hg']

namespace Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {Q : Type u₃}
  [Category.{v₃} Q] {Δl : A ⥤ Q} {Δr : Q ⥤ A} (adj : Δl ⊣ Δr) {P₁ : A ⥤ Q} {P₂ : Q ⥤ A}
  {G : A ⥤ B} {R : B ⥤ A} (e : 𝟭 A ≅ P₁ ⋙ Δr ⋙ Δl ⋙ P₂) (e' : P₁ ⋙ P₂ ≅ G ⋙ R)

/-- The map `M ⟶ R (G M)` of a diagonal: the counit at `P₁ M`, carried by `P₂`. -/
def diagonalUnit : 𝟭 A ⟶ G ⋙ R where
  app M := e.hom.app M ≫ P₂.map (adj.counit.app (P₁.obj M)) ≫ e'.hom.app M
  naturality M N f := by
    have h₁ : f ≫ e.hom.app N = e.hom.app M ≫ P₂.map (Δl.map (Δr.map (P₁.map f))) :=
      e.hom.naturality f
    have h₂ : P₂.map (Δl.map (Δr.map (P₁.map f))) ≫ P₂.map (adj.counit.app (P₁.obj N)) =
        P₂.map (adj.counit.app (P₁.obj M)) ≫ P₂.map (P₁.map f) := by
      rw [← P₂.map_comp, ← P₂.map_comp]
      exact congrArg (fun g => P₂.map g) (adj.counit.naturality (P₁.map f))
    have h₃ : P₂.map (P₁.map f) ≫ e'.hom.app N = e'.hom.app M ≫ (G ⋙ R).map f :=
      e'.hom.naturality f
    dsimp at h₁ h₃ ⊢
    rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
    simp only [assoc]

variable [HasZeroMorphisms A] [HasZeroMorphisms Q]

/-- **The map of a diagonal is non-zero** at `M` when the diagonal does not kill `P₁ M` and both
`Δ_* Δ^! P₁ M` and `P₁ M` come from a full subcategory on which `P₂` is faithful. -/
theorem diagonalUnit_app_ne_zero [Δr.PreservesZeroMorphisms] [P₂.PreservesZeroMorphisms]
    {S : Type u₄} [Category.{v₄} S] [HasZeroMorphisms S] (E : S ⥤ Q) [E.Full]
    [E.PreservesZeroMorphisms] [(E ⋙ P₂).Faithful] {M : A} {A₁ A₂ : S}
    (a : E.obj A₁ ≅ Δl.obj (Δr.obj (P₁.obj M))) (b : E.obj A₂ ≅ P₁.obj M)
    (hM : ¬ IsZero (Δr.obj (P₁.obj M))) : (diagonalUnit adj e e').app M ≠ 0 := fun h => by
  refine Functor.map_ne_zero_of_comp_faithful E P₂ a b (adj.counit_app_ne_zero hM) ?_
  change e.hom.app M ≫ P₂.map (adj.counit.app (P₁.obj M)) ≫ e'.hom.app M = 0 at h
  rwa [← cancel_mono (e'.hom.app M), ← cancel_epi (e.hom.app M), zero_comp, comp_zero]

omit [HasZeroMorphisms A] [HasZeroMorphisms Q]

/-- **A transpose which does not vanish is invertible** between objects isomorphic to one object
of a full subcategory all of whose non-zero endomorphisms are invertible. -/
theorem isIso_transposeUnit_app [HasZeroMorphisms A] [HasZeroMorphisms B] {F : A ⥤ B}
    [R.PreservesZeroMorphisms] (adjp : F ⊣ R) (η : 𝟭 A ⟶ G ⋙ R) {M : A} (hη : η.app M ≠ 0)
    {S : Type u₄} [Category.{v₄} S] [HasZeroMorphisms S] (E : S ⥤ B) [E.Full]
    [E.PreservesZeroMorphisms] {P : S} (hP : ∀ g : P ⟶ P, g ≠ 0 → IsIso g)
    (a : E.obj P ≅ F.obj M) (b : E.obj P ≅ G.obj M) :
    IsIso ((transposeUnit adjp η).app M) := by
  obtain ⟨g, hg⟩ := E.map_surjective (a.hom ≫ (transposeUnit adjp η).app M ≫ b.inv)
  have h : (transposeUnit adjp η).app M = a.inv ≫ E.map g ≫ b.hom := by
    rw [hg]; simp
  have : IsIso g := hP g fun h0 => hη <| (transposeUnit_app_eq_zero_iff adjp η M).1 <| by
    rw [h, h0, E.map_zero, zero_comp, comp_zero]
  rw [h]
  infer_instance

end Adjunction

end CategoryTheory
