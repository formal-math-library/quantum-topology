import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Functors from state resolutions

A state resolution of a category `C` in a category `D` gives every object of `C` a nonempty
type of states, every state an object of `D`, and every morphism of `C` a map between any two
states over its ends, compatibly with composition but not necessarily with identities. This is
the shape of a state sum construction, with triangulations as states. When idempotents split
in `D`, the images of the cylinder idempotents form a functor, which is monoidal, respectively
braided, when the resolution respects tensor products, respectively braidings.

## Main results

* `DefectTQFT.StateResolution.toFunctor`: the functor of idempotent images.
* `DefectTQFT.StateResolution.map_inclusion`: it restricts the maps between states to images.
* `DefectTQFT.StateResolution.TensorData.monoidal`: it is monoidal.
* `DefectTQFT.StateResolution.TensorData.braided`: it is braided.
-/

open CategoryTheory MonoidalCategory

universe v u v' u' w

noncomputable section

namespace DefectTQFT

/-- States over the objects of `C`, with their objects of `D`, and maps between states over each
morphism of `C` which compose through an arbitrary intermediate state. -/
structure StateResolution (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] where
  /-- The states over an object. -/
  State : C → Type w
  /-- Every object has a state. -/
  nonempty : ∀ X, Nonempty (State X)
  /-- The object of a state. -/
  obj : ∀ {X}, State X → D
  /-- The map between two states over a morphism. -/
  map : ∀ {X Y : C}, (X ⟶ Y) → ∀ (t : State X) (u : State Y), obj t ⟶ obj u
  /-- Maps compose through any intermediate state. -/
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (t : State X) (u : State Y) (v : State Z),
    map f t u ≫ map g u v = map (f ≫ g) t v

namespace StateResolution

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (R : StateResolution.{v, u, v', u', w} C D) {X Y : C}

attribute [reassoc (attr := simp)] map_comp

/-- The idempotent of a state: its map over the identity. -/
def proj (t : R.State X) : R.obj t ⟶ R.obj t := R.map (𝟙 X) t t

/-- A map absorbs the idempotent of its source. -/
@[reassoc (attr := simp)]
theorem proj_map (f : X ⟶ Y) (t : R.State X) (u : R.State Y) :
    R.proj t ≫ R.map f t u = R.map f t u := by
  simp [proj]

/-- A map absorbs the idempotent of its target. -/
@[reassoc (attr := simp)]
theorem map_proj (f : X ⟶ Y) (t : R.State X) (u : R.State Y) :
    R.map f t u ≫ R.proj u = R.map f t u := by
  simp [proj]

/-- A chosen state over an object. -/
def chosen (X : C) : R.State X := Classical.choice (R.nonempty X)

variable [IsIdempotentComplete D]

/-- The idempotent of the chosen state splits. -/
theorem exists_splitting (X : C) : ∃ (Y : D) (i : Y ⟶ R.obj (R.chosen X))
    (e : R.obj (R.chosen X) ⟶ Y), i ≫ e = 𝟙 Y ∧ e ≫ i = R.proj (R.chosen X) :=
  IsIdempotentComplete.idempotents_split _ _ (R.map_proj _ _ _)

/-- The image of the idempotent of the chosen state. -/
def imageObj (X : C) : D := (R.exists_splitting X).choose

/-- The map from the image into the chosen state. -/
def chosenInclusion (X : C) : R.imageObj X ⟶ R.obj (R.chosen X) :=
  (R.exists_splitting X).choose_spec.choose

/-- The map from the chosen state onto the image. -/
def chosenRetraction (X : C) : R.obj (R.chosen X) ⟶ R.imageObj X :=
  (R.exists_splitting X).choose_spec.choose_spec.choose

/-- The image is a retract of the chosen state. -/
@[reassoc (attr := simp)]
theorem chosenInclusion_chosenRetraction (X : C) :
    R.chosenInclusion X ≫ R.chosenRetraction X = 𝟙 _ :=
  (R.exists_splitting X).choose_spec.choose_spec.choose_spec.1

/-- The retraction onto the image splits the idempotent of the chosen state. -/
@[reassoc (attr := simp)]
theorem chosenRetraction_chosenInclusion (X : C) :
    R.chosenRetraction X ≫ R.chosenInclusion X = R.proj (R.chosen X) :=
  (R.exists_splitting X).choose_spec.choose_spec.choose_spec.2

/-- The inclusion into the chosen state absorbs its idempotent. -/
@[reassoc (attr := simp)]
theorem chosenInclusion_proj (X : C) :
    R.chosenInclusion X ≫ R.proj (R.chosen X) = R.chosenInclusion X := by
  rw [← chosenRetraction_chosenInclusion, chosenInclusion_chosenRetraction_assoc]

/-- The functor of images of the idempotents of a state resolution. -/
def toFunctor : C ⥤ D where
  obj := R.imageObj
  map {X Y} f := R.chosenInclusion X ≫ R.map f (R.chosen X) (R.chosen Y) ≫ R.chosenRetraction Y
  map_id X := by
    rw [← proj, chosenInclusion_proj_assoc, chosenInclusion_chosenRetraction]
  map_comp f g := by simp

/-- The map from the image into any state. -/
def inclusion (t : R.State X) : R.toFunctor.obj X ⟶ R.obj t :=
  R.chosenInclusion X ≫ R.map (𝟙 X) (R.chosen X) t

/-- The map from any state onto the image. -/
def retraction (t : R.State X) : R.obj t ⟶ R.toFunctor.obj X :=
  R.map (𝟙 X) t (R.chosen X) ≫ R.chosenRetraction X

/-- The image is a retract of every state. -/
@[reassoc (attr := simp)]
theorem inclusion_retraction (t : R.State X) : R.inclusion t ≫ R.retraction t = 𝟙 _ := by
  dsimp only [inclusion, retraction, toFunctor]
  rw [Category.assoc, map_comp_assoc, Category.comp_id, ← proj, chosenInclusion_proj_assoc,
    chosenInclusion_chosenRetraction]

/-- The image splits the idempotent of every state. -/
@[reassoc (attr := simp)]
theorem retraction_inclusion (t : R.State X) : R.retraction t ≫ R.inclusion t = R.proj t := by
  simp [toFunctor, inclusion, retraction, proj]

instance (t : R.State X) : IsSplitMono (R.inclusion t) :=
  ⟨⟨⟨R.retraction t, R.inclusion_retraction t⟩⟩⟩

/-- The inclusion into a state absorbs its idempotent. -/
@[reassoc (attr := simp)]
theorem inclusion_proj (t : R.State X) : R.inclusion t ≫ R.proj t = R.inclusion t := by
  simp [toFunctor, inclusion]

/-- The retraction from a state absorbs its idempotent. -/
@[reassoc (attr := simp)]
theorem proj_retraction (t : R.State X) : R.proj t ≫ R.retraction t = R.retraction t := by
  simp [toFunctor, retraction]

/-- The inclusions into two states of one object differ by the map over the identity. -/
@[reassoc]
theorem inclusion_map_id (t t' : R.State X) :
    R.inclusion t ≫ R.map (𝟙 X) t t' = R.inclusion t' := by
  simp [toFunctor, inclusion]

/-- The functor restricts the maps between states to the images. -/
@[reassoc]
theorem map_inclusion (f : X ⟶ Y) (t : R.State X) (u : R.State Y) :
    R.toFunctor.map f ≫ R.inclusion u = R.inclusion t ≫ R.map f t u := by
  simp [toFunctor, inclusion]

/-- The functor is computed by any two states. -/
theorem map_eq (f : X ⟶ Y) (t : R.State X) (u : R.State Y) :
    R.toFunctor.map f = R.inclusion t ≫ R.map f t u ≫ R.retraction u := by
  rw [← map_inclusion_assoc, inclusion_retraction, Category.comp_id]

variable [MonoidalCategory C] [MonoidalCategory D]

omit [IsIdempotentComplete D] in
/-- Compatibility of a state resolution with tensor products. The coherence isomorphisms of `C`
are compared with those of `D` up to the idempotents of the states. -/
structure TensorData where
  /-- The state over the unit. -/
  unit : R.State (𝟙_ C)
  /-- The product of two states. -/
  tensor : ∀ {X Y}, R.State X → R.State Y → R.State (X ⊗ Y)
  /-- The state over the unit gives the unit. -/
  εIso : 𝟙_ D ≅ R.obj unit
  /-- The product of two states gives the tensor product. -/
  μIso : ∀ {X Y} (t : R.State X) (u : R.State Y), R.obj t ⊗ R.obj u ≅ R.obj (tensor t u)
  /-- The idempotent of the unit state is trivial. -/
  proj_unit : R.proj unit = 𝟙 _
  /-- Maps respect products. -/
  map_tensor : ∀ {X Y X' Y'} (f : X ⟶ Y) (g : X' ⟶ Y') (t : R.State X) (u : R.State Y)
    (t' : R.State X') (u' : R.State Y'),
    (R.map f t u ⊗ₘ R.map g t' u') ≫ (μIso u u').hom =
      (μIso t t').hom ≫ R.map (f ⊗ₘ g) (tensor t t') (tensor u u')
  /-- Products of states are associative up to idempotents. -/
  associativity : ∀ {X Y Z} (t : R.State X) (u : R.State Y) (v : R.State Z),
    (μIso t u).hom ▷ R.obj v ≫ (μIso (tensor t u) v).hom ≫
        R.map (α_ X Y Z).hom (tensor (tensor t u) v) (tensor t (tensor u v)) =
      (α_ (R.obj t) (R.obj u) (R.obj v)).hom ≫ (R.proj t ⊗ₘ (R.proj u ⊗ₘ R.proj v)) ≫
        R.obj t ◁ (μIso u v).hom ≫ (μIso t (tensor u v)).hom
  /-- The unit state is a left unit up to idempotents. -/
  left_unitality : ∀ {X} (t : R.State X),
    εIso.hom ▷ R.obj t ≫ (μIso unit t).hom ≫ R.map (λ_ X).hom (tensor unit t) t =
      (λ_ (R.obj t)).hom ≫ R.proj t
  /-- The unit state is a right unit up to idempotents. -/
  right_unitality : ∀ {X} (t : R.State X),
    R.obj t ◁ εIso.hom ≫ (μIso t unit).hom ≫ R.map (ρ_ X).hom (tensor t unit) t =
      (ρ_ (R.obj t)).hom ≫ R.proj t

namespace TensorData

variable {R} (T : R.TensorData)

omit [IsIdempotentComplete D] in
/-- The idempotent of a product is the product of the idempotents. -/
@[reassoc]
theorem μIso_hom_proj (t : R.State X) (u : R.State Y) :
    (T.μIso t u).hom ≫ R.proj (T.tensor t u) = (R.proj t ⊗ₘ R.proj u) ≫ (T.μIso t u).hom := by
  simp only [proj, T.map_tensor, id_tensorHom_id]

/-- The image of the unit is the unit. -/
def unitIso : 𝟙_ D ≅ R.toFunctor.obj (𝟙_ C) where
  hom := T.εIso.hom ≫ R.retraction T.unit
  inv := R.inclusion T.unit ≫ T.εIso.inv
  hom_inv_id := by simp [T.proj_unit]

/-- The image of a product is the product of the images. -/
def tensorIso (X Y : C) :
    R.toFunctor.obj X ⊗ R.toFunctor.obj Y ≅ R.toFunctor.obj (X ⊗ Y) where
  hom := (R.inclusion (R.chosen X) ⊗ₘ R.inclusion (R.chosen Y)) ≫
    (T.μIso _ _).hom ≫ R.retraction (T.tensor (R.chosen X) (R.chosen Y))
  inv := R.inclusion (T.tensor (R.chosen X) (R.chosen Y)) ≫ (T.μIso _ _).inv ≫
    (R.retraction (R.chosen X) ⊗ₘ R.retraction (R.chosen Y))
  hom_inv_id := by
    simp only [Category.assoc, retraction_inclusion_assoc, μIso_hom_proj_assoc,
      Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, inclusion_proj_assoc,
      inclusion_retraction, id_tensorHom_id]
  inv_hom_id := by
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, retraction_inclusion]
    rw [← μIso_hom_proj_assoc, Iso.inv_hom_id_assoc, proj_retraction, inclusion_retraction]

/-- The unit isomorphism followed by the inclusion into the unit state. -/
@[reassoc]
theorem unitIso_hom_inclusion : T.unitIso.hom ≫ R.inclusion T.unit = T.εIso.hom := by
  simp [unitIso, T.proj_unit]

/-- The tensor isomorphism followed by the inclusion into the product of any two states. -/
@[reassoc]
theorem tensorIso_hom_inclusion (t : R.State X) (u : R.State Y) :
    (T.tensorIso X Y).hom ≫ R.inclusion (T.tensor t u) =
      (R.inclusion t ⊗ₘ R.inclusion u) ≫ (T.μIso t u).hom := by
  simp only [tensorIso, Category.assoc]
  rw [← R.inclusion_map_id (T.tensor (R.chosen X) (R.chosen Y)) (T.tensor t u),
    retraction_inclusion_assoc, proj_map, ← id_tensorHom_id, ← T.map_tensor,
    tensorHom_comp_tensorHom_assoc, inclusion_map_id, inclusion_map_id]

/-- The functor of images is monoidal. -/
def coreMonoidal : R.toFunctor.CoreMonoidal where
  εIso := T.unitIso
  μIso := T.tensorIso
  μIso_hom_natural_left {X Y} f X' := by
    let t := R.chosen X
    let u := R.chosen Y
    let t' := R.chosen X'
    rw [← cancel_mono (R.inclusion (T.tensor u t'))]
    simp only [Category.assoc, T.tensorIso_hom_inclusion, R.map_inclusion _ (T.tensor t t'),
      T.tensorIso_hom_inclusion_assoc]
    rw [← tensorHom_id, ← tensorHom_id, ← T.map_tensor, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, R.map_inclusion _ t, Category.id_comp, inclusion_map_id]
  μIso_hom_natural_right {X Y} X' f := by
    let t := R.chosen X
    let u := R.chosen Y
    let t' := R.chosen X'
    rw [← cancel_mono (R.inclusion (T.tensor t' u))]
    simp only [Category.assoc, T.tensorIso_hom_inclusion, R.map_inclusion _ (T.tensor t' t),
      T.tensorIso_hom_inclusion_assoc]
    rw [← id_tensorHom, ← id_tensorHom, ← T.map_tensor, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, R.map_inclusion _ t, Category.id_comp, inclusion_map_id]
  associativity X Y Z := by
    let t := R.chosen X
    let u := R.chosen Y
    let v := R.chosen Z
    rw [← cancel_mono (R.inclusion (T.tensor t (T.tensor u v)))]
    simp only [Category.assoc, R.map_inclusion _ (T.tensor (T.tensor t u) v),
      T.tensorIso_hom_inclusion, T.tensorIso_hom_inclusion_assoc]
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      T.tensorIso_hom_inclusion]
    rw [show ((R.inclusion t ⊗ₘ R.inclusion u) ≫ (T.μIso t u).hom) ⊗ₘ R.inclusion v =
        ((R.inclusion t ⊗ₘ R.inclusion u) ⊗ₘ R.inclusion v) ≫ (T.μIso t u).hom ▷ R.obj v by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]]
    simp only [Category.assoc, T.associativity, associator_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, inclusion_proj, ← id_tensorHom, Category.comp_id]
  left_unitality X := by
    let t := R.chosen X
    rw [← cancel_mono (R.inclusion t)]
    simp only [Category.assoc, R.map_inclusion _ (T.tensor T.unit t),
      T.tensorIso_hom_inclusion_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, T.unitIso_hom_inclusion,
      Category.id_comp, tensorHom_def' T.εIso.hom, Category.assoc, T.left_unitality,
      leftUnitor_naturality_assoc, inclusion_proj]
  right_unitality X := by
    let t := R.chosen X
    rw [← cancel_mono (R.inclusion t)]
    simp only [Category.assoc, R.map_inclusion _ (T.tensor t T.unit),
      T.tensorIso_hom_inclusion_assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, T.unitIso_hom_inclusion,
      Category.id_comp, tensorHom_def _ T.εIso.hom, Category.assoc, T.right_unitality,
      rightUnitor_naturality_assoc, inclusion_proj]

/-- The monoidal structure on the functor of images. -/
@[implicit_reducible]
def monoidal : R.toFunctor.Monoidal := T.coreMonoidal.toMonoidal

variable [BraidedCategory C] [BraidedCategory D]

/-- If maps respect the braiding up to idempotents, the functor of images is braided. -/
@[implicit_reducible]
def braided (h : ∀ {X Y : C} (t : R.State X) (u : R.State Y),
    (T.μIso t u).hom ≫ R.map (β_ X Y).hom (T.tensor t u) (T.tensor u t) =
      (β_ (R.obj t) (R.obj u)).hom ≫ (R.proj u ⊗ₘ R.proj t) ≫ (T.μIso u t).hom) :
    R.toFunctor.Braided where
  toMonoidal := T.monoidal
  braided X Y := by
    let t := R.chosen X
    let u := R.chosen Y
    change (T.tensorIso X Y).hom ≫ R.toFunctor.map (β_ X Y).hom =
      (β_ _ _).hom ≫ (T.tensorIso Y X).hom
    rw [← cancel_mono (R.inclusion (T.tensor u t))]
    simp only [Category.assoc, R.map_inclusion _ (T.tensor t u), T.tensorIso_hom_inclusion,
      T.tensorIso_hom_inclusion_assoc, h, BraidedCategory.braiding_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, inclusion_proj]

end TensorData

end StateResolution

end DefectTQFT
