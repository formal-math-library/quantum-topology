import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ColimitLegs
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.TipNaturality

/-!
# Retracts of diagrams give retracts of colimits

A functor into diagrams carries a retract to a retract of diagrams. If both of these have colimit
cocones the tips form a retract, and at every index the idempotent of the diagrams followed by
the leg is the leg followed by the idempotent of the tips.

## Main definitions

* `HigherFusion.SplitColimits.restrictEvalIso`: evaluation after restriction.

## Main results

* `HigherFusion.SplitColimits.exists_retract_of_legs`
* `HigherFusion.SplitColimits.exists_retract_of_colimits`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat

namespace HigherFusion.SplitColimits

/-- Universal morphisms out of a retract give a retract of their targets. -/
theorem exists_retract_of_legs {A C Z : Type*} [Category A] [Category C] [Category Z] (F : A ⥤ Z)
    (K : C ⥤ Z) {g r : A} (s : r ⟶ g) (p : g ⟶ r) (hsp : s ≫ p = 𝟙 r) {x₀ x₁ : C}
    (l₀ : F.obj g ⟶ K.obj x₀) (l₁ : F.obj r ⟶ K.obj x₁)
    (h₀ : ∀ y, Function.Surjective fun τ : x₀ ⟶ y => l₀ ≫ K.map τ)
    (h₁ : ∀ y, Function.Bijective fun τ : x₁ ⟶ y => l₁ ≫ K.map τ) :
    ∃ (π : x₀ ⟶ x₁) (ι : x₁ ⟶ x₀), ι ≫ π = 𝟙 x₁ ∧
      l₀ ≫ K.map (π ≫ ι) = F.map (p ≫ s) ≫ l₀ := by
  obtain ⟨π, hπ : l₀ ≫ K.map π = F.map p ≫ l₁⟩ := h₀ x₁ (F.map p ≫ l₁)
  obtain ⟨ι, hι : l₁ ≫ K.map ι = F.map s ≫ l₀⟩ := (h₁ x₀).2 (F.map s ≫ l₀)
  refine ⟨π, ι, (h₁ x₁).1 ?_, ?_⟩
  · change l₁ ≫ K.map (ι ≫ π) = l₁ ≫ K.map (𝟙 x₁)
    rw [K.map_comp, reassoc_of% hι, hπ, ← Category.assoc, ← F.map_comp, hsp, F.map_id,
      Category.id_comp, K.map_id, Category.comp_id]
  · rw [K.map_comp, reassoc_of% hπ, hι, ← Category.assoc, ← F.map_comp]

/-- An idempotent of a restriction through a natural leg. -/
theorem idempotent_through_leg {Z Z' W : Type*} [Category Z] [Category Z'] [Category W]
    {res : Z' ⥤ Z} {ev : Z ⥤ W} {evi evt : Z' ⥤ W} (ρ : res ⋙ ev ≅ evi) (a : evi ⟶ evt)
    {c d : Z'} (m : c ⟶ d) (e : res.obj c ⟶ res.obj c) (t : d ⟶ d)
    (h : e ≫ res.map m = res.map (m ≫ t)) :
    ρ.inv.app c ≫ ev.map e ≫ ρ.hom.app c ≫ a.app c ≫ evt.map m =
      a.app c ≫ evt.map m ≫ evt.map t := by
  have h₁ : ρ.hom.app c ≫ evi.map m = ev.map (res.map m) ≫ ρ.hom.app d :=
    (ρ.hom.naturality m).symm
  have h₂ : ρ.hom.app c ≫ evi.map (m ≫ t) = ev.map (res.map (m ≫ t)) ≫ ρ.hom.app d :=
    (ρ.hom.naturality (m ≫ t)).symm
  rw [← a.naturality m, reassoc_of% h₁, ← ev.map_comp_assoc, h, ← reassoc_of% h₂,
    Iso.inv_hom_id_app_assoc, a.naturality, evt.map_comp]

/-- An equation of morphisms into constants, read before the restriction. -/
theorem eq_of_restrict_iso {C Z Z' : Type*} [Category C] [Category Z] [Category Z']
    {K : C ⥤ Z'} {res : Z' ⥤ Z} {K' : C ⥤ Z} (R : K ⋙ res ≅ K') {c : Z'} {w : Z}
    (i : res.obj c ≅ w) {x : C} (m : c ⟶ K.obj x) (t : x ⟶ x) (f : w ⟶ w)
    (h : (i.inv ≫ res.map m ≫ R.hom.app x) ≫ K'.map t =
      f ≫ i.inv ≫ res.map m ≫ R.hom.app x) :
    (i.hom ≫ f ≫ i.inv) ≫ res.map m = res.map (m ≫ K.map t) := by
  have hR : res.map (K.map t) ≫ R.hom.app x = R.hom.app x ≫ K'.map t := R.hom.naturality t
  simp only [Category.assoc] at h
  rw [← cancel_mono (R.hom.app x)]
  simp only [Functor.map_comp, Category.assoc, hR]
  rw [← h, Iso.hom_inv_id_assoc]

/-- Two restricted universal legs give a retract, read through any natural leg. -/
theorem exists_retract_through_legs {A C Z Z' W : Type*} [Category A] [Category C] [Category Z]
    [Category Z'] [Category W] (F : A ⥤ Z) {g r : A} (s : r ⟶ g) (p : g ⟶ r)
    (hsp : s ≫ p = 𝟙 r) {K : C ⥤ Z'} {res : Z' ⥤ Z} {K' : C ⥤ Z} (R : K ⋙ res ≅ K')
    (evt : Z' ⥤ W) {c₀ c₁ : Z'} (i₀ : res.obj c₀ ≅ F.obj g) (i₁ : res.obj c₁ ≅ F.obj r)
    {x₀ x₁ : C} (m₀ : c₀ ⟶ K.obj x₀) (m₁ : c₁ ⟶ K.obj x₁) [IsIso (evt.map m₀)]
    [IsIso (evt.map m₁)]
    (u₀ : ∀ y, Function.Bijective fun τ : x₀ ⟶ y => (res.map m₀ ≫ R.hom.app x₀) ≫ K'.map τ)
    (u₁ : ∀ y, Function.Bijective fun τ : x₁ ⟶ y => (res.map m₁ ≫ R.hom.app x₁) ≫ K'.map τ) :
    ∃ (π : x₀ ⟶ x₁) (ι : x₁ ⟶ x₀) (E₀ : evt.obj c₀ ≅ (K ⋙ evt).obj x₀)
      (_E₁ : evt.obj c₁ ≅ (K ⋙ evt).obj x₁), ι ≫ π = 𝟙 x₁ ∧
      ∀ {ev : Z ⥤ W} {evi : Z' ⥤ W} (ρ : res ⋙ ev ≅ evi) (a : evi ⟶ evt),
        ρ.inv.app c₀ ≫ ev.map (i₀.hom ≫ F.map (p ≫ s) ≫ i₀.inv) ≫ ρ.hom.app c₀ ≫ a.app c₀ ≫
            E₀.hom =
          a.app c₀ ≫ E₀.hom ≫ (K ⋙ evt).map (π ≫ ι) := by
  obtain ⟨π, ι, hιπ, he⟩ := exists_retract_of_legs F K' s p hsp
    (i₀.inv ≫ res.map m₀ ≫ R.hom.app x₀) (i₁.inv ≫ res.map m₁ ≫ R.hom.app x₁)
    (fun y a => by
      obtain ⟨τ, hτ⟩ := (u₀ y).2 (i₀.hom ≫ a)
      exact ⟨τ, by simpa using congrArg (i₀.inv ≫ ·) hτ⟩)
    (fun y => by
      refine ⟨fun τ τ' h => (u₁ y).1 ?_, fun a => ?_⟩
      · simpa using congrArg (i₁.hom ≫ ·) h
      · obtain ⟨τ, hτ⟩ := (u₁ y).2 (i₁.hom ≫ a)
        exact ⟨τ, by simpa using congrArg (i₁.inv ≫ ·) hτ⟩)
  exact ⟨π, ι, asIso (evt.map m₀), asIso (evt.map m₁), hιπ, fun ρ a =>
    idempotent_through_leg ρ a m₀ _ (K.map (π ≫ ι)) (eq_of_restrict_iso R i₀ m₀ (π ≫ ι) _ he)⟩

variable {Y : NUpleSimplicialSpace.{0} 2} {J : Type} [SmallCategory J]

/-- Evaluation after restriction to the base is evaluation at the image. -/
def restrictEvalIso (Y : NUpleSimplicialSpace.{0} 2) (j : J) :
    hoCat.map (restrictDiagrams (chainShapeMap (WithTerminal.incl (C := J))) Y) ⋙
        hoCat.map (evalChain j Y) ≅
      hoCat.map (evalChain (WithTerminal.incl.obj j) Y) :=
  eqToIso ((hoCat.map_comp _ _).symm.trans
    (congrArg hoCat.map (evalChain_restrict (X := Y) WithTerminal.incl j)))

/-- **Retracts of colimits.** With the idempotent read at every index through the leg. -/
theorem exists_retract_of_colimits (hY : IsCompleteNFoldSegal Y) {A : Type*} [Category A]
    (F : A ⥤ hoCat (coherentHom (𝟭 _) (chainShape J) Y)) {g r : A} (s : r ⟶ g) (p : g ⟶ r)
    (hsp : s ≫ p = 𝟙 r) {c₀ c₁ : CoherentMap (chainShape (WithTerminal J)) Y}
    (h₀ : IsColimitCocone (chainShapeMap (WithTerminal.incl (C := J))) c₀)
    (h₁ : IsColimitCocone (chainShapeMap (WithTerminal.incl (C := J))) c₁)
    (i₀ : (hoCat.map (restrictDiagrams (chainShapeMap (WithTerminal.incl (C := J))) Y)).obj
      (hoCat.mk (functorObj c₀)) ≅ F.obj g)
    (i₁ : (hoCat.map (restrictDiagrams (chainShapeMap (WithTerminal.incl (C := J))) Y)).obj
      (hoCat.mk (functorObj c₁)) ≅ F.obj r) :
    ∃ (x₀ x₁ : hoCat Y) (π : x₀ ⟶ x₁) (ι : x₁ ⟶ x₀)
      (E₀ : (hoCat.map (evalChain WithTerminal.star Y)).obj (hoCat.mk (functorObj c₀)) ≅
        (constantDiagrams hY (chainShape (WithTerminal J)) ⋙
          hoCat.map (evalChain WithTerminal.star Y)).obj x₀)
      (_E₁ : (hoCat.map (evalChain WithTerminal.star Y)).obj (hoCat.mk (functorObj c₁)) ≅
        (constantDiagrams hY (chainShape (WithTerminal J)) ⋙
          hoCat.map (evalChain WithTerminal.star Y)).obj x₁),
      ι ≫ π = 𝟙 x₁ ∧ ∀ j : J,
        (restrictEvalIso Y j).inv.app _ ≫
          (hoCat.map (evalChain j Y)).map (i₀.hom ≫ F.map (p ≫ s) ≫ i₀.inv) ≫
          (restrictEvalIso Y j).hom.app _ ≫
          (chainArrow hY (WithTerminal.starTerminal.from (WithTerminal.incl.obj j))).app
            (hoCat.mk (functorObj c₀)) ≫ E₀.hom =
        (chainArrow hY (WithTerminal.starTerminal.from (WithTerminal.incl.obj j))).app
            (hoCat.mk (functorObj c₀)) ≫ E₀.hom ≫
          (constantDiagrams hY (chainShape (WithTerminal J)) ⋙
            hoCat.map (evalChain WithTerminal.star Y)).map (π ≫ ι) := by
  obtain ⟨x₀, m₀, h₀', u₀⟩ := exists_colimit_leg hY h₀
  obtain ⟨x₁, m₁, h₁', u₁⟩ := exists_colimit_leg hY h₁
  obtain ⟨π, ι, E₀, E₁, hι, he⟩ := exists_retract_through_legs F s p hsp
    (constantDiagramsRestrictIso hY (chainShapeMap (WithTerminal.incl (C := J))))
    (hoCat.map (evalChain WithTerminal.star Y)) i₀ i₁ m₀ m₁ u₀ u₁
  exact ⟨x₀, x₁, π, ι, E₀, E₁, hι, fun j => he (restrictEvalIso Y j)
    (chainArrow hY (WithTerminal.starTerminal.from (WithTerminal.incl.obj j)))⟩

end HigherFusion.SplitColimits
