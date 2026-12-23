/-
The morphisms between the generated representations of the gadget quiver.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Generators
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Morphisms between generated representations

Each generated representation maps to the unit at its node, receives the unit at every sink acted
on by its object there, and those at `c`, `d`, `d'` acted on map to those at `s` and `s'`; the
composites with the morphisms from the sinks are given by the morphisms `f i` and by unitors.

* `FieldTheoryResults.Spherical.Gadget.Rep.fromSink`: the morphisms from the sinks.
* `FieldTheoryResults.Spherical.Gadget.Rep.toS`, `toS'`, `toC`, `toD`, `toD'`: the morphisms to the units.
* `FieldTheoryResults.Spherical.Gadget.Rep.ofC`, `ofD`, `ofC'`, `ofD'`: the morphisms between the
  generated representations.
* `FieldTheoryResults.Spherical.Gadget.Rep.fromSink_comp`: their composites.
-/

namespace FieldTheoryResults.Spherical.Gadget.Rep

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZeroObject
open scoped MonoidalRightAction

universe v u

variable {n : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] (G : C) (f : Fin n → (G ⊗ G ⟶ G))

attribute [local instance] rightAction

/-- The unit at a sink, acted on by an object, is supported there. -/
theorem isSupported_single_act (p : Vert n) (x : C) :
    (single (G := G) (f := f) p (𝟙_ C) ⊙ᵣ x).IsSupported p :=
  fun _ hq => (tensorRight x).map_isZero (isZero_single_obj hq _)

variable {G f} in
/-- The unit at the sink `y i`, acted on by the object of a representation there, maps to that
representation when it vanishes at the further vertex. -/
noncomputable def fromSink (P : Rep G f) (hP : IsZero (P.obj .top)) (i : Fin n) :
    single (.node (.y i)) (𝟙_ C) ⊙ᵣ P.obj (.node (.y i)) ⟶ P :=
  fromSupported (isSupported_single_act G f _ _)
    (eqToHom (single_obj_self (G := G) (f := f) (.node (.y i)) (𝟙_ C)) ▷ _ ≫
      (λ_ (P.obj (.node (.y i)))).hom)
    fun q hq => by
      rcases q with u | _
      · cases u <;> simp [Vert.depth] at hq
      · exact hP

variable {G f} in
/-- The component of the morphism from a sink. -/
theorem fromSink_app (P : Rep G f) (hP : IsZero (P.obj .top)) (i : Fin n) :
    (fromSink P hP i).app (.node (.y i)) =
      eqToHom (single_obj_self (G := G) (f := f) (.node (.y i)) (𝟙_ C)) ▷ _ ≫
        (λ_ (P.obj (.node (.y i)))).hom :=
  fromSupported_app ..

variable {G f} in
/-- The morphism from a sink is invertible there. -/
instance isIso_fromSink_app (P : Rep G f) (hP : IsZero (P.obj .top)) (i : Fin n) :
    IsIso ((fromSink P hP i).app (.node (.y i))) := by
  rw [fromSink_app]
  infer_instance

/-- The representation generated at `s` maps to the unit at `s`. -/
noncomputable def toS : atS G f ⟶ single (.node .s) (𝟙_ C) :=
  toSupportedOfBefore (isSupported_single _ _)
    (eqToHom (single_obj_self (G := G) (f := f) (.node .s) (𝟙_ C)).symm) fun q hq => by
    rcases q with u | _
    · cases u <;> simp [Vert.depth] at hq
    · simp [Vert.depth] at hq

/-- The representation generated at `s'` maps to the unit at `s'`. -/
noncomputable def toS' : atS' G f ⟶ single (.node .s') (𝟙_ C) :=
  toSupportedOfBefore (isSupported_single _ _)
    (eqToHom (single_obj_self (G := G) (f := f) (.node .s') (𝟙_ C)).symm) fun q hq => by
    rcases q with u | _
    · cases u <;> simp [Vert.depth] at hq
    · simp [Vert.depth] at hq

/-- The representation generated at `c` maps to the unit at `c`. -/
noncomputable def toC : atC G f ⟶ single (.node .c) (𝟙_ C) :=
  toSupportedOfBefore (isSupported_single _ _)
    (eqToHom (single_obj_self (G := G) (f := f) (.node .c) (𝟙_ C)).symm) fun q hq => by
    rcases q with u | _
    · cases u <;> first | exact isZero_zero C | simp [Vert.depth] at hq
    · simp [Vert.depth] at hq

/-- The representation generated at `d` maps to the unit at `d`. -/
noncomputable def toD : atD G f ⟶ single (.node .d) (𝟙_ C) :=
  toSupportedOfBefore (isSupported_single _ _)
    (eqToHom (single_obj_self (G := G) (f := f) (.node .d) (𝟙_ C)).symm) fun q hq => by
    rcases q with u | _
    · cases u <;> first | exact isZero_zero C | simp [Vert.depth] at hq
    · simp [Vert.depth] at hq

/-- The representation generated at `d'` maps to the unit at `d'`. -/
noncomputable def toD' : atD' G f ⟶ single (.node .d') (𝟙_ C) :=
  toSupportedOfBefore (isSupported_single _ _)
    (eqToHom (single_obj_self (G := G) (f := f) (.node .d') (𝟙_ C)).symm) fun q hq => by
    rcases q with u | _
    · cases u <;> first | exact isZero_zero C | simp [Vert.depth] at hq
    · simp [Vert.depth] at hq

/-- The morphisms to the units are invertible at their nodes. -/
theorem isIso_to_app :
    IsIso ((toS G f).app (.node .s)) ∧ IsIso ((toS' G f).app (.node .s')) ∧
      IsIso ((toC G f).app (.node .c)) ∧ IsIso ((toD G f).app (.node .d)) ∧
      IsIso ((toD' G f).app (.node .d')) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [toS, toS', toC, toD, toD', toSupportedOfBefore_app]
    infer_instance

/-- The representation generated at `c`, acted on by `G`, maps to that generated at `s`. -/
@[reducible]
noncomputable def ofC : atC G f ⊙ᵣ G ⟶ atS G f where
  app
    | .node .c => (λ_ G).hom
    | .node (.y i) => f i
    | .node .s => 0
    | .node .s' => 0
    | .node .d => 0
    | .node .d' => 0
    | .top => 0
  comm_act e := by
    cases e with
    | a i =>
      change G ◁ (λ_ G).hom ≫ f i = ((α_ G (𝟙_ C) G).inv ≫ (ρ_ G).hom ▷ G) ≫ f i
      simp
    | _ => exact (isZero_tensor ((tensorRight G).map_isZero (isZero_zero C))).eq_of_src _ _
  comm_arr e := by cases e <;> exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
  comm_mark _ _ := (isZero_zero C).eq_of_tgt _ _

/-- The representation generated at `d`, acted on by `G`, maps to that generated at `s`. -/
@[reducible]
noncomputable def ofD : atD G f ⊙ᵣ G ⟶ atS G f where
  app
    | .node .d => (λ_ G).hom
    | .node (.y _) => (λ_ G).hom
    | .node .s => 0
    | .node .s' => 0
    | .node .c => 0
    | .node .d' => 0
    | .top => 0
  comm_act e := by
    cases e <;> exact (isZero_tensor ((tensorRight G).map_isZero (isZero_zero C))).eq_of_src _ _
  comm_arr e := by
    cases e with
    | b i =>
      change (λ_ G).hom ≫ 𝟙 G = 𝟙 (𝟙_ C) ▷ G ≫ (λ_ G).hom
      simp
    | _ => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
  comm_mark _ _ := (isZero_zero C).eq_of_tgt _ _

/-- The representation generated at `d'`, acted on by `G`, maps to that generated at `s'`. -/
@[reducible]
noncomputable def ofD' : atD' G f ⊙ᵣ G ⟶ atS' G f where
  app
    | .node .d' => (λ_ G).hom
    | .node (.y _) => (λ_ G).hom
    | .node .s => 0
    | .node .s' => 0
    | .node .c => 0
    | .node .d => 0
    | .top => 0
  comm_act e := by
    cases e <;> exact (isZero_tensor ((tensorRight G).map_isZero (isZero_zero C))).eq_of_src _ _
  comm_arr e := by
    cases e with
    | b' i =>
      change (λ_ G).hom ≫ 𝟙 G = 𝟙 (𝟙_ C) ▷ G ≫ (λ_ G).hom
      simp
    | _ => exact ((tensorRight G).map_isZero (isZero_zero C)).eq_of_src _ _
  comm_mark _ _ := (isZero_zero C).eq_of_tgt _ _

/-- The representation generated at `c`, acted on by the unit, maps to that generated at `s'`. -/
@[reducible]
noncomputable def ofC' : atC G f ⊙ᵣ 𝟙_ C ⟶ atS' G f where
  app
    | .node .c => (ρ_ (𝟙_ C)).hom
    | .node (.y _) => (ρ_ G).hom
    | .node .s => 0
    | .node .s' => 0
    | .node .d => 0
    | .node .d' => 0
    | .top => 0
  comm_act e := by
    cases e with
    | a i =>
      change G ◁ (ρ_ (𝟙_ C)).hom ≫ (ρ_ G).hom =
        ((α_ G (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ G).hom ▷ 𝟙_ C) ≫ (ρ_ G).hom
      monoidal
    | _ =>
      exact (isZero_tensor ((tensorRight (𝟙_ C)).map_isZero (isZero_zero C))).eq_of_src _ _
  comm_arr e := by
    cases e <;> exact ((tensorRight (𝟙_ C)).map_isZero (isZero_zero C)).eq_of_src _ _
  comm_mark _ _ := (isZero_zero C).eq_of_tgt _ _

/-- The morphisms from the sinks, followed by the morphisms between the generated
representations, are the morphisms from the sinks after `f i` and after unitors. -/
theorem fromSink_comp (i : Fin n) :
    (αᵣ (single (G := G) (f := f) (.node (.y i)) (𝟙_ C)) G G).hom ≫
          fromSink (atC G f) (isZero_zero C) i ⊵ᵣ G ≫ ofC G f =
        single (.node (.y i)) (𝟙_ C) ⊴ᵣ f i ≫ fromSink (atS G f) (isZero_zero C) i ∧
      (αᵣ (single (G := G) (f := f) (.node (.y i)) (𝟙_ C)) (𝟙_ C) G).hom ≫
          fromSink (atD G f) (isZero_zero C) i ⊵ᵣ G ≫ ofD G f =
        single (.node (.y i)) (𝟙_ C) ⊴ᵣ (λ_ G).hom ≫ fromSink (atS G f) (isZero_zero C) i ∧
      (αᵣ (single (G := G) (f := f) (.node (.y i)) (𝟙_ C)) (𝟙_ C) G).hom ≫
          fromSink (atD' G f) (isZero_zero C) i ⊵ᵣ G ≫ ofD' G f =
        single (.node (.y i)) (𝟙_ C) ⊴ᵣ (λ_ G).hom ≫ fromSink (atS' G f) (isZero_zero C) i ∧
      (αᵣ (single (G := G) (f := f) (.node (.y i)) (𝟙_ C)) G (𝟙_ C)).hom ≫
          fromSink (atC G f) (isZero_zero C) i ⊵ᵣ 𝟙_ C ≫ ofC' G f =
        single (.node (.y i)) (𝟙_ C) ⊴ᵣ (ρ_ G).hom ≫ fromSink (atS' G f) (isZero_zero C) i := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (isSupported_single_act G f _ _).hom_ext_src ?_ <;>
    simp only [comp_app] <;> rw [fromSink_app]
  · change (α_ _ G G).inv ≫ _ ▷ G ≫ f i = _ ◁ f i ≫ _
    rw [fromSink_app, whisker_exchange_assoc]
    simp
  · change (α_ _ (𝟙_ C) G).inv ≫ _ ▷ G ≫ (λ_ G).hom = _ ◁ (λ_ G).hom ≫ _
    rw [fromSink_app, whisker_exchange_assoc]
    simp
  · change (α_ _ (𝟙_ C) G).inv ≫ _ ▷ G ≫ (λ_ G).hom = _ ◁ (λ_ G).hom ≫ _
    rw [fromSink_app, whisker_exchange_assoc]
    simp
  · change (α_ _ G (𝟙_ C)).inv ≫ _ ▷ 𝟙_ C ≫ (ρ_ G).hom = _ ◁ (ρ_ G).hom ≫ _
    rw [fromSink_app, whisker_exchange_assoc]
    simp

end FieldTheoryResults.Spherical.Gadget.Rep
