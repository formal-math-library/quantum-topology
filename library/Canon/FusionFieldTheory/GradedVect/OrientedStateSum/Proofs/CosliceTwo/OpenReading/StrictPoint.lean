/-
Values of the chains which are the base at a point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativePaths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowPoints
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.ExponentialRestriction

/-!
# Values strict at a point

Values of the chains which are constant at the base on a point up to homotopy are in the class of
values with the same base and head which are the base on that point.  The homotopy at the point
can be taken constant at the last vertex of the chains, so it extends over the union of that
vertex and the point.  The extension gives paths between the values, constant at the last vertex.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.exists_strictPoint`: **values strict at a point.**
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite HigherCat
open CartesianMonoidalCategory (toUnit toUnit_unique lift)

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- **Values strict at a point.** See the module's doc. -/
theorem exists_strictPoint (hY : Canon.IsInjectivelyFibrant Y) (V : SquareValues F Y)
    (x : 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶ F)
    (hx : SameClass (chainsInto ◁ x ≫ V.value) (toUnit _ ≫ pointMapOf Y V.base)) :
    ∃ V' : SquareValues F Y, V'.base = V.base ∧ V'.head = V.head ∧
      chainsInto ◁ x ≫ V'.value = toUnit _ ≫ pointMapOf Y V.base ∧
      SameClass V.value V'.value ∧
      ∃ G : chainsTimes F ⟶ Canon.pathDiagram Y,
        G ≫ Canon.pathDiagram.eval Y 0 = V.value ∧ G ≫ Canon.pathDiagram.eval Y 1 = V'.value ∧
          atChain 1 F ≫ G = toUnit _ ≫ pointMapOf Y V.base ≫ constPaths Y := by
  let T := 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
  let b : T ⟶ Y := pointMapOf Y V.base
  have hj : atChain 1 T ≫ toUnit _ = 𝟙 T := toUnit_unique _ _
  obtain ⟨q, hq₀, hq₁, hqj⟩ := exists_paths_retraction hY (atChain 1 T) (toUnit _) hj
    (chainsInto ◁ x ≫ V.value) b (by
      rw [← Category.assoc, atChain_naturality, Category.assoc, V.value_last, ← Category.assoc,
        toUnit_unique (x ≫ toUnit F) (𝟙 T), Category.id_comp]) hx
  let c : T ⟶ chainsInto := constantChain 1 T
  have : Mono c := mono_of_mono_fac (toUnit_unique (c ≫ toUnit _) (𝟙 T))
  have : Mono x := mono_of_mono_fac (toUnit_unique (x ≫ toUnit F) (𝟙 T))
  let A := pushout (c ▷ T) (T ◁ x)
  let e : A ⟶ chainsTimes F := pushout.desc (chainsInto ◁ x) (c ▷ F) (whisker_exchange c x).symm
  have hm : ∀ j, Mono (e.app j) := fun j ↦ by
    have : Mono (c.app j) := inferInstance
    have : Mono (x.app j) := inferInstance
    refine Canon.mono_of_isPushout_tensor (c := c.app j) (i := x.app j)
      ((IsPushout.of_hasPushout (c ▷ T) (T ◁ x)).map ((evaluation _ SSet.{0}).obj j)) ?_ ?_
    · exact (NatTrans.comp_app _ _ _).symm.trans (NatTrans.congr_app (pushout.inl_desc _ _ _) j)
    · exact (NatTrans.comp_app _ _ _).symm.trans (NatTrans.congr_app (pushout.inr_desc _ _ _) j)
  have : Mono e := NatTrans.mono_of_mono_app _
  have hc : c ▷ F = CartesianMonoidalCategory.snd T F ≫ atChain 1 F := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    ext l z
    rfl
  have hcT : c ▷ T = CartesianMonoidalCategory.snd T T ≫ atChain 1 T := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    ext l z
    rfl
  let H : A ⟶ Canon.pathDiagram Y := pushout.desc q (toUnit _ ≫ b ≫ constPaths Y) (by
    rw [hcT, Category.assoc, hqj, ← Category.assoc (T ◁ x)]
    exact congrArg (· ≫ b ≫ constPaths Y) (toUnit_unique _ _))
  have h₀ : H ≫ Canon.pathDiagram.eval Y 0 = e ≫ V.value := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc]
      exact hq₀
    · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, Category.assoc, Category.assoc,
        constPaths_eval, Category.comp_id, hc, Category.assoc, V.value_last, ← Category.assoc]
      exact congrArg (· ≫ b) (toUnit_unique _ _)
  have := Canon.mapSpace.kanComplex (X := A) hY
  have := Canon.mapSpace.fibration_precomp e hY
  obtain ⟨ε, hε⟩ := edgePaths_surjective H
  have hε₁ : (Canon.mapSpace A Y).δ 1 ε =
      (Canon.mapSpace.precomp e Y).app _ (Canon.mapSpace.ofHom V.value) := by
    obtain ⟨w, hw⟩ := Canon.mapSpace.ofHom_surjective ((Canon.mapSpace A Y).δ 1 ε)
    rw [Canon.mapSpace.precomp_ofHom, ← hw, ← edgePaths_eval ε 0 1 (by decide) w hw.symm, hε, h₀]
  obtain ⟨γ, hγ, hγε⟩ := Canon.exists_lift_edge (Canon.mapSpace.precomp e Y)
    (Canon.mapSpace.ofHom V.value) 1 ε hε₁
  let G := edgePaths γ
  have hG₀ : G ≫ Canon.pathDiagram.eval Y 0 = V.value :=
    edgePaths_eval γ 0 1 (by decide) _ hγ
  have hG : e ≫ G = H := by
    rw [comp_edgePaths, hγε, hε]
  have hl : chainsInto ◁ x ≫ G ≫ Canon.pathDiagram.eval Y 1 = toUnit _ ≫ b := by
    refine Eq.trans ?_ hq₁
    rw [← Category.assoc]
    refine congrArg (· ≫ Canon.pathDiagram.eval Y 1) ?_
    rw [← pushout.inl_desc (chainsInto ◁ x) (c ▷ F) (whisker_exchange c x).symm, Category.assoc,
      hG, pushout.inl_desc]
  have hr : atChain 1 F ≫ G = toUnit _ ≫ b ≫ constPaths Y := by
    have := congrArg (lift (toUnit F) (𝟙 F) ≫ pushout.inr (c ▷ T) (T ◁ x) ≫ ·) hG
    rw [← Category.assoc (pushout.inr _ _), pushout.inr_desc, hc, ← Category.assoc,
      ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
      pushout.inr_desc] at this
    exact this.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ b ≫ constPaths Y) (toUnit_unique _ _)))
  have hlast : atChain 1 F ≫ G ≫ Canon.pathDiagram.eval Y 1 = toUnit _ ≫ b := by
    rw [← Category.assoc, hr, Category.assoc, Category.assoc, constPaths_eval, Category.comp_id]
  exact ⟨{ V with value := G ≫ Canon.pathDiagram.eval Y 1, value_last := hlast }, rfl, rfl, hl,
    hG₀ ▸ sameClass_of_paths hY G, G, hG₀, rfl, hr⟩

end FusionFieldTheory.CosliceTwo.SquareValues
