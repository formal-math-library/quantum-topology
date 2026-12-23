/-
The extension of a fully faithful functor to the Karoubi envelope is an equivalence when the
target is idempotent complete and every object of it is a retract of an image.
-/
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# The extension of a fully faithful functor to the Karoubi envelope

Let `G : C ⥤ D` be a functor. Mathlib extends it to `(functorExtension₂ C D).obj G`, a functor
`Karoubi C ⥤ Karoubi D`, and, when `D` is idempotent complete, to
`(functorExtension C D).obj G`, a functor `Karoubi C ⥤ D`.

* `CategoryTheory.Idempotents.functorExtension₂_obj_faithful`, `functorExtension₂_obj_full`: the
  extension to the Karoubi envelopes of a faithful (fully faithful) functor is faithful (full).
* `CategoryTheory.Idempotents.functorExtension₂_obj_essSurj`: the extension of a fully faithful
  functor is essentially surjective when every object of `D` is a retract of an object in the
  image of `G`.
* `CategoryTheory.Idempotents.functorExtension_obj_isEquivalence`: under the same hypothesis,
  and for `D` idempotent complete, the extension `Karoubi C ⥤ D` is an equivalence.
* `CategoryTheory.Idempotents.functorExtension_obj_additive`: the extension of an additive functor
  is additive.
* `CategoryTheory.Idempotents.toKaroubiCompFunctorExtensionObjIso`: the extension restricts to
  `G` on `C`.
-/

open CategoryTheory

namespace CategoryTheory.Idempotents

variable {C D : Type*} [Category C] [Category D] (G : C ⥤ D)

/-- The extension of a faithful functor to the Karoubi envelopes is faithful. -/
theorem functorExtension₂_obj_faithful [G.Faithful] :
    ((functorExtension₂ C D).obj G).Faithful where
  map_injective {P Q f g} h := by
    ext
    apply G.map_injective
    exact congrArg Karoubi.Hom.f h

/-- The extension of a fully faithful functor to the Karoubi envelopes is full. -/
theorem functorExtension₂_obj_full [G.Full] [G.Faithful] :
    ((functorExtension₂ C D).obj G).Full where
  map_surjective {P Q} h := by
    let f : G.obj P.X ⟶ G.obj Q.X := h.f
    have hf : G.map (G.preimage f) = f := G.map_preimage f
    refine ⟨⟨G.preimage f, G.map_injective ?_⟩, ?_⟩
    · rw [G.map_comp, G.map_comp, hf]
      exact h.comm
    · ext
      exact hf

/-- The extension of a fully faithful functor `G : C ⥤ D` to the Karoubi envelopes is
essentially surjective when every object of `D` is a retract of an object in the image of
`G`. -/
theorem functorExtension₂_obj_essSurj [G.Full] [G.Faithful]
    (hG : ∀ Y : D, ∃ (X : C) (i : Y ⟶ G.obj X) (π : G.obj X ⟶ Y), i ≫ π = 𝟙 Y) :
    ((functorExtension₂ C D).obj G).EssSurj where
  mem_essImage Q := by
    obtain ⟨X, i, π, hiπ⟩ := hG Q.X
    have hq : G.map (G.preimage (π ≫ Q.p ≫ i)) = π ≫ Q.p ≫ i := G.map_preimage _
    have hq₀ : G.preimage (π ≫ Q.p ≫ i) ≫ G.preimage (π ≫ Q.p ≫ i) =
        G.preimage (π ≫ Q.p ≫ i) := by
      apply G.map_injective
      rw [G.map_comp, hq]
      simp only [Category.assoc, reassoc_of% hiπ, Karoubi.idem_assoc]
    refine ⟨⟨X, G.preimage (π ≫ Q.p ≫ i), hq₀⟩, ⟨?_⟩⟩
    refine
      { hom := ⟨π ≫ Q.p, ?_⟩
        inv := ⟨Q.p ≫ i, ?_⟩
        hom_inv_id := ?_
        inv_hom_id := ?_ }
    · change G.map (G.preimage (π ≫ Q.p ≫ i)) ≫ (π ≫ Q.p) ≫ Q.p = π ≫ Q.p
      rw [hq]
      simp only [Category.assoc, reassoc_of% hiπ, Karoubi.idem]
    · change Q.p ≫ (Q.p ≫ i) ≫ G.map (G.preimage (π ≫ Q.p ≫ i)) = Q.p ≫ i
      rw [hq]
      simp only [Category.assoc, reassoc_of% hiπ, Karoubi.idem_assoc]
    · ext
      change (π ≫ Q.p) ≫ Q.p ≫ i = G.map (G.preimage (π ≫ Q.p ≫ i))
      rw [hq]
      simp only [Category.assoc, Karoubi.idem_assoc]
    · ext
      change (Q.p ≫ i) ≫ π ≫ Q.p = Q.p
      simp only [Category.assoc, reassoc_of% hiπ, Karoubi.idem]

/-- The extension to the Karoubi envelope of a fully faithful functor `G : C ⥤ D` into an
idempotent complete category is an equivalence when every object of `D` is a retract of an
object in the image of `G`. -/
theorem functorExtension_obj_isEquivalence [IsIdempotentComplete D] [G.Full] [G.Faithful]
    (hG : ∀ Y : D, ∃ (X : C) (i : Y ⟶ G.obj X) (π : G.obj X ⟶ Y), i ≫ π = 𝟙 Y) :
    ((functorExtension C D).obj G).IsEquivalence := by
  have : ((functorExtension₂ C D).obj G).IsEquivalence :=
    { faithful := functorExtension₂_obj_faithful G
      full := functorExtension₂_obj_full G
      essSurj := functorExtension₂_obj_essSurj G hG }
  change ((functorExtension₂ C D).obj G ⋙ (toKaroubiEquivalence D).inverse).IsEquivalence
  infer_instance

/-- The extension to the Karoubi envelope of a functor into an idempotent complete category
restricts to the functor. -/
noncomputable def toKaroubiCompFunctorExtensionObjIso [IsIdempotentComplete D] :
    toKaroubi C ⋙ (functorExtension C D).obj G ≅ G :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app G)
      (toKaroubiEquivalence D).inverse ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft G (toKaroubiEquivalence D).unitIso.symm ≪≫ G.rightUnitor

/-- The extension of an additive functor into an idempotent complete category to the Karoubi
envelope is additive. -/
theorem functorExtension_obj_additive {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [IsIdempotentComplete D] (G : C ⥤ D) [G.Additive] :
    ((functorExtension C D).obj G).Additive := by
  have : ((functorExtension₂ C D).obj G).Additive :=
    { map_add := fun {P Q f g} => Karoubi.hom_ext _ _ (G.map_add (f := f.f) (g := g.f)) }
  change ((functorExtension₂ C D).obj G ⋙ (toKaroubiEquivalence D).inverse).Additive
  infer_instance

end CategoryTheory.Idempotents
