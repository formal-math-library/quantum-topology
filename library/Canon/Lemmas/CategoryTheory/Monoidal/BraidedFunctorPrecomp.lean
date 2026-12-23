/-
Precomposition of braided functors with a braided equivalence.
-/
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Lemmas.TensorCat.Functor

/-!
# Precomposition with a braided equivalence

If a braided functor `E : C ⥤ C'` is an equivalence of categories, then precomposition with it
identifies the braided functors out of `C'` with those out of `C`, monoidal natural transformations
included.

## Main definitions and results

* `CategoryTheory.BraidedFunctor.precomp E`: precomposition with `E`.
* `CategoryTheory.BraidedFunctor.isEquivalence_precomp`: it is an equivalence.
-/

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C'] [BraidedCategory C']
  (D : Type u₃) [Category.{v₃} D] [MonoidalCategory D] [BraidedCategory D]

namespace BraidedFunctor

variable (E : C ⥤ C') [E.Braided]

/-- Precomposition of braided functors with the braided functor `E`. -/
def precomp : BraidedFunctor C' D ⥤ BraidedFunctor C D where
  obj F := { toFunctor := E ⋙ F.toFunctor }
  map θ := { hom := Functor.whiskerLeft E θ.hom }

variable {D} {E}

omit [BraidedCategory D] in
/-- A natural transformation whose restriction along a braided equivalence is monoidal is
monoidal. -/
theorem isMonoidal_of_whiskerLeft [E.IsEquivalence] {F G : C' ⥤ D} [F.LaxMonoidal]
    [G.LaxMonoidal] (θ : F ⟶ G) [NatTrans.IsMonoidal (Functor.whiskerLeft E θ)] :
    NatTrans.IsMonoidal θ where
  unit := by
    have h := NatTrans.IsMonoidal.unit (τ := Functor.whiskerLeft E θ)
    simp only [Functor.comp_obj, comp_ε, Functor.whiskerLeft_app, Category.assoc,
      NatTrans.naturality] at h
    exact (cancel_mono (G.map (ε E))).1 (by simpa only [Category.assoc] using h)
  tensor X Y := by
    let a := E.objObjPreimageIso X
    let b := E.objObjPreimageIso Y
    have h := NatTrans.IsMonoidal.tensor (τ := Functor.whiskerLeft E θ) (E.objPreimage X)
      (E.objPreimage Y)
    simp only [Functor.comp_obj, comp_μ, Functor.whiskerLeft_app, Category.assoc,
      NatTrans.naturality] at h
    have h' : μ F (E.obj (E.objPreimage X)) (E.obj (E.objPreimage Y)) ≫ θ.app _ =
        (θ.app _ ⊗ₘ θ.app _) ≫ μ G _ _ :=
      (cancel_mono (G.map (μ E _ _))).1 (by simpa only [Category.assoc] using h)
    rw [← cancel_epi (F.map a.hom ⊗ₘ F.map b.hom), Functor.LaxMonoidal.μ_natural_assoc,
      θ.naturality, reassoc_of% h', ← Functor.LaxMonoidal.μ_natural,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, θ.naturality,
      θ.naturality]

variable (D) (E)

/-- Precomposition with a braided equivalence is an equivalence of the categories of braided
functors. -/
theorem isEquivalence_precomp [E.IsEquivalence] : (precomp D E).IsEquivalence where
  faithful :=
    { map_injective := fun {F G} s t h => Hom.ext
        (((Functor.whiskeringLeft C C' D).obj E).map_injective (congrArg Hom.hom h)) }
  full :=
    { map_surjective := fun {F G} t => by
        obtain ⟨θ, hθ⟩ := ((Functor.whiskeringLeft C C' D).obj E).map_surjective t.hom
        have : NatTrans.IsMonoidal (Functor.whiskerLeft E θ) := by
          rw [show Functor.whiskerLeft E θ = t.hom from hθ]
          exact t.isMonoidal
        exact ⟨{ hom := θ, isMonoidal := isMonoidal_of_whiskerLeft (E := E) θ }, Hom.ext hθ⟩ }
  essSurj :=
    { mem_essImage := fun F => by
        let e := E.asEquivalence
        let : e.functor.Braided := ‹E.Braided›
        let : e.inverse.Braided := TensorCat.inverseBraided e
        have : e.IsMonoidal := TensorCat.isMonoidal_inverseMonoidal e
        have : NatTrans.IsMonoidal e.unitIso.hom :=
          inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.unit)
        let i : F.toFunctor ≅ e.functor ⋙ e.inverse ⋙ F.toFunctor :=
          F.toFunctor.leftUnitor.symm ≪≫ Functor.isoWhiskerRight e.unitIso F.toFunctor ≪≫
            Functor.associator _ _ _
        have : NatTrans.IsMonoidal i.hom := by
          dsimp only [i, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
          infer_instance
        let G : BraidedFunctor C' D := { toFunctor := e.inverse ⋙ F.toFunctor }
        have : NatTrans.IsMonoidal (F₁ := F.toFunctor) (F₂ := ((precomp D E).obj G).toFunctor) i.hom :=
          ‹NatTrans.IsMonoidal i.hom›
        exact ⟨G, ⟨{ hom := { hom := i.inv, isMonoidal := inferInstanceAs (NatTrans.IsMonoidal i.inv) }
                     inv := { hom := i.hom }
                     hom_inv_id := Hom.ext i.inv_hom_id
                     inv_hom_id := Hom.ext i.hom_inv_id }⟩⟩ }

end BraidedFunctor

end CategoryTheory
