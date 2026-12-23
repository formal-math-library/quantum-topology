/-
Endomorphisms of maps of slots are seen on the added colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic

/-!
# Respecting cells are seen on the added colours

A cell of a map of slots which respects the carried actions and is an identity on the added colours
is one on every open forest, and the open forest of distinct colours has a section up to a cell.
So such a cell is an identity.

## Main results

* `Push.Forest.eq_refl_of_respects`: the criterion.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q : ℕ}

/-- A respecting cell which is an identity on the added colours is one on every open forest. -/
theorem openForest_whiskerLeft_eq {G : slots a q ⟶ slots a q} {Φ : G ≅ G}
    (e : ∀ y, Carries (act m q y) (act m q y) G) (hΦ : ∀ y, Respects Φ (e y) (e y))
    (h₀ : addAll i q ◁ Φ.hom = 𝟙 _) :
    ∀ {L : List PUnit.{o + 1}} (cs : NestColouring q L),
      openForest m i q cs ◁ Φ.hom = 𝟙 _
  | [], _ => h₀
  | _ :: L, (y, cs) => by
    have ih := openForest_whiskerLeft_eq e hΦ h₀ cs
    have hC := HomFunctor.compTensorLeft_natural_right a (openForest m i q cs) Φ.hom
    have hy : tensorHom₂ (𝟙 (𝟙 a)) Φ.hom ▷ act m q y ≫ (e y).hom =
        (e y).hom ≫ act m q y ◁ Φ.hom := hΦ y
    rw [ih, HomFunctor.tensorHom₂_id, Category.comp_id] at hC
    have hT : tensorHom (𝟙 a) (openForest m i q cs) ◁ tensorHom₂ (𝟙 (𝟙 a)) Φ.hom = 𝟙 _ := by
      rw [← cancel_mono (compTensorLeft a (openForest m i q cs) G).hom, Category.id_comp]
      exact hC
    have hy' : act m q y ◁ Φ.hom =
        (e y).inv ≫ tensorHom₂ (𝟙 (𝟙 a)) Φ.hom ▷ act m q y ≫ (e y).hom := by
      rw [hy, Iso.inv_hom_id_assoc]
    rw [comp_whiskerLeft, hy', Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [whisker_assoc_symm, hT]
    simp

variable (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv)
include r

/-- Some open forest of distinct colours has a section up to a cell. -/
theorem exists_openForest_section : ∀ q : ℕ,
    ∃ (L : List PUnit.{o + 1}) (cs : NestColouring q L) (s : slots a q ⟶ nest (letterObj a) L),
      Nonempty (s ≫ openForest m i q cs ≅ 𝟙 (slots a q))
  | 0 => ⟨[], PUnit.unit, 𝟙 _, ⟨λ_ _⟩⟩
  | q + 1 => by
    obtain ⟨L, cs, s, ⟨η⟩⟩ := exists_openForest_section q
    exact ⟨PUnit.unit :: L, (0, cs.map Fin.succ), tensorHom (𝟙 a) s,
      ⟨whiskerLeftIso _ (whiskerRightIso
          (tensorIso (Iso.refl _) (mapCell (ColourMap.add m i q) (Iso.refl _) cs).symm ≪≫
            (compTensorLeft a _ _).symm) _ ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _ (pantsRightUnit r _) ≪≫ ρ_ _) ≪≫
        compTensorLeft a s _ ≪≫ tensorIso (Iso.refl _) η ≪≫ tensorId a _⟩⟩

/-- **A respecting cell of a map of slots which is an identity on the added colours is one.** -/
theorem eq_refl_of_respects {G : slots a q ⟶ slots a q} {Φ : G ≅ G}
    (e : ∀ y, Carries (act m q y) (act m q y) G) (hΦ : ∀ y, Respects Φ (e y) (e y))
    (h₀ : addAll i q ◁ Φ.hom = 𝟙 _) : Φ = Iso.refl G := by
  obtain ⟨L, cs, s, ⟨η⟩⟩ := exists_openForest_section.{0} (m := m) r q
  refine Iso.ext (whiskerLeft_injective_of_iso η ?_)
  rw [openForest_whiskerLeft_eq.{0} e hΦ h₀ cs, Iso.refl_hom, Bicategory.whiskerLeft_id]

end BordismPresentation.Push.Forest
