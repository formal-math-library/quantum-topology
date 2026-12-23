/-
Deligne–Kelly products of families of vector spaces are recognised at the point families.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Points

/-!
# Deligne–Kelly products of families of vector spaces

* `FamilyDual.isDeligneKellyProduct_of_points`: a cocontinuous bilinear functor on families
  indexed by `S` and by `T` that carries the pairs of points bijectively to the points indexed
  by `R` exhibits the families indexed by `R` as their Deligne–Kelly product.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor PrTensorLemmas

universe u

variable {k : Type u} [Field k] {R S T : Type u}

attribute [local instance] famPreadditive famLinear

/-- A cocontinuous bilinear functor of families that carries the pairs of points bijectively to
the points is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_of_points {F : Fam k S ⥤ Fam k T ⥤ Fam k R}
    (hF : IsCocontinuousBilinear k F) (e : R ≃ S × T)
    (j : ∀ r : R, (F.obj (point k (e r).1)).obj (point k (e r).2) ≅ point k r) :
    IsDeligneKellyProduct k F where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hF
  isEquivalence L _ _ _ _ :=
    { faithful := ⟨fun {G G'} α β h => InducedCategory.hom_ext
        (natTrans_ext_point G.property fun r => by
          have hpt : α.hom.app ((F.obj (point k (e r).1)).obj (point k (e r).2)) =
              β.hom.app ((F.obj (point k (e r).1)).obj (point k (e r).2)) :=
            congrArg (fun τ => NatTrans.app (NatTrans.app τ.hom (point k (e r).1))
              (point k (e r).2)) h
          rw [← cancel_epi (G.obj.map (j r).hom), α.hom.naturality, β.hom.naturality, hpt])⟩
      full := ⟨fun {G G'} θ => by
        let θ' : ∀ X Y, G.obj.obj ((F.obj X).obj Y) ⟶ G'.obj.obj ((F.obj X).obj Y) :=
          fun X Y => (θ.hom.app X).app Y
        obtain ⟨α, hα⟩ := exists_natTrans_point G.property G'.property fun r =>
          G.obj.map (j r).inv ≫ θ' (point k (e r).1) (point k (e r).2) ≫ G'.obj.map (j r).hom
        refine ⟨ObjectProperty.homMk α, InducedCategory.hom_ext
          (natTrans_ext_point₂ ((postcompBilinear k L F hF).obj G).property fun s t => ?_)⟩
        change α.app ((F.obj (point k s)).obj (point k t)) = θ' (point k s) (point k t)
        have key : ∀ r, α.app ((F.obj (point k (e r).1)).obj (point k (e r).2)) =
            θ' (point k (e r).1) (point k (e r).2) := fun r => by
          rw [← cancel_mono (G'.obj.map (j r).hom), ← α.naturality, hα,
            ← G.obj.map_comp_assoc, Iso.hom_inv_id, G.obj.map_id]
          exact Category.id_comp _
        obtain ⟨r, hr⟩ := e.surjective (s, t)
        obtain ⟨rfl, rfl⟩ : (e r).1 = s ∧ (e r).2 = t := by simp [hr]
        exact key r⟩
      essSurj := ⟨fun F' => by
        obtain ⟨G, hG, hGj⟩ := exists_point_value (S := R) (L := L)
          (fun r => familySingle (e r).1 ⋙ (toFunctors k S).inverse ⋙
            F'.obj.flip.obj (point k (e r).2))
          fun r => isCocontinuousLinear_single (F'.property.2 _) _
        have key : ∀ (s : S) (t : T), Nonempty
            (G.obj ((F.obj (point k s)).obj (point k t)) ≅
              (F'.obj.obj (point k s)).obj (point k t)) := fun s t => by
          obtain ⟨r, hr⟩ := e.surjective (s, t)
          obtain ⟨rfl, rfl⟩ : (e r).1 = s ∧ (e r).2 = t := by simp [hr]
          exact ⟨G.mapIso (j r) ≪≫ (hGj r).some⟩
        let φ := fun s t => (key s t).some
        let GF := (postcompBilinear k L F hF).obj ⟨G, hG⟩
        obtain ⟨α, hα⟩ := exists_natTrans_point₂ GF.property F'.property fun s t => (φ s t).hom
        obtain ⟨β, hβ⟩ := exists_natTrans_point₂ F'.property GF.property fun s t => (φ s t).inv
        refine ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ ⟨α, β,
          natTrans_ext_point₂ GF.property fun s t => ?_,
          natTrans_ext_point₂ F'.property fun s t => ?_⟩⟩⟩
        · rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ]
          exact (φ s t).hom_inv_id
        · rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ]
          exact (φ s t).inv_hom_id⟩ }

end BraidedDualizability.FamilyDual
