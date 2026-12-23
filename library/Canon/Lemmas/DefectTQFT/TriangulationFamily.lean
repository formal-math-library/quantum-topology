import Canon.Lemmas.DefectTQFT.StateResolution

/-!
# Orbifold functors from triangulation families

A triangulation family from `C` to `B` records, for objects of `C`, states (triangulations) with
their objects of `B` (decorated duals), and for morphisms of `C` the morphisms of `B` which
triangulate them between two states. A functor on `B` is invariant for the family when it takes
one value on all triangulations of a morphism relative to the states of its ends. An invariant
monoidal functor then gives a state resolution with tensor data, so a monoidal functor on `C`,
which is braided when the family respects braidings.

## Main results

* `DefectTQFT.TriangulationFamily.resolution`: the state resolution of an invariant functor.
* `DefectTQFT.TriangulationFamily.TensorData.tensorData`: its tensor data.
* `DefectTQFT.TriangulationFamily.TensorData.braided`: the resulting functor is braided.
* `DefectTQFT.TriangulationFamily.TensorData.map_unit`: its value on an endomorphism of the unit.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v₁ u₁ v' u' w

noncomputable section

namespace DefectTQFT

/-- States over the objects of `C` with their objects of `B`, and the morphisms of `B` which
triangulate a morphism of `C` between two states. -/
structure TriangulationFamily (C : Type u) [Category.{v} C] (B : Type u₁) [Category.{v₁} B] where
  /-- The states over an object. -/
  State : C → Type w
  /-- Every object has a state. -/
  nonempty : ∀ X, Nonempty (State X)
  /-- The object of a state. -/
  obj : ∀ {X}, State X → B
  /-- The morphisms which triangulate a morphism between two states. -/
  Triangulates : ∀ {X Y : C}, (X ⟶ Y) → ∀ (t : State X) (u : State Y), (obj t ⟶ obj u) → Prop
  /-- States over the ends of a morphism extend to a triangulation of it. -/
  exists_triangulates : ∀ {X Y : C} (f : X ⟶ Y) (t : State X) (u : State Y),
    ∃ m, Triangulates f t u m
  /-- Glued triangulations triangulate the composite. -/
  comp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {t : State X} {u : State Y} {v : State Z}
    {m : obj t ⟶ obj u} {m' : obj u ⟶ obj v},
    Triangulates f t u m → Triangulates g u v m' → Triangulates (f ≫ g) t v (m ≫ m')

namespace TriangulationFamily

variable {C : Type u} [Category.{v} C] {B : Type u₁} [Category.{v₁} B]
  (S : TriangulationFamily.{v, u, v₁, u₁, w} C B) {D : Type u'} [Category.{v'} D]

/-- A functor takes one value on all triangulations of a morphism relative to two states. -/
abbrev IsInvariant (Z : B ⥤ D) : Prop :=
  ∀ {X Y : C} {f : X ⟶ Y} {t : S.State X} {u : S.State Y} {m m' : S.obj t ⟶ S.obj u},
    S.Triangulates f t u m → S.Triangulates f t u m' → Z.map m = Z.map m'

/-- A chosen triangulation of a morphism relative to two states. -/
def chosenTriangulation {X Y : C} (f : X ⟶ Y) (t : S.State X) (u : S.State Y) :
    S.obj t ⟶ S.obj u :=
  (S.exists_triangulates f t u).choose

/-- The chosen triangulation is one. -/
theorem triangulates_chosenTriangulation {X Y : C} (f : X ⟶ Y) (t : S.State X)
    (u : S.State Y) : S.Triangulates f t u (S.chosenTriangulation f t u) :=
  (S.exists_triangulates f t u).choose_spec

variable {S}

/-- The state resolution of an invariant functor. -/
abbrev resolution {Z : B ⥤ D} (hZ : S.IsInvariant Z) : StateResolution.{v, u, v', u', w} C D where
  State := S.State
  nonempty := S.nonempty
  obj t := Z.obj (S.obj t)
  map f t u := Z.map (S.chosenTriangulation f t u)
  map_comp f g t u v := by
    rw [← Z.map_comp]
    exact hZ (S.comp (S.triangulates_chosenTriangulation f t u)
      (S.triangulates_chosenTriangulation g u v)) (S.triangulates_chosenTriangulation _ t v)

/-- The resolution takes the value of the functor on any triangulation. -/
theorem resolution_map {Z : B ⥤ D} (hZ : S.IsInvariant Z) {X Y : C} {f : X ⟶ Y}
    {t : S.State X} {u : S.State Y} {m : S.obj t ⟶ S.obj u} (h : S.Triangulates f t u m) :
    (resolution hZ).map f t u = Z.map m :=
  hZ (S.triangulates_chosenTriangulation f t u) h

variable (S) [MonoidalCategory C] [MonoidalCategory B]

/-- Disjoint union of states and triangulations, with the empty state whose trivial cylinder is
triangulated by the identity. -/
structure TensorData where
  /-- The state over the unit. -/
  unit : S.State (𝟙_ C)
  /-- The product of two states. -/
  tensor : ∀ {X Y}, S.State X → S.State Y → S.State (X ⊗ Y)
  /-- The state over the unit gives the unit. -/
  εIso : 𝟙_ B ≅ S.obj unit
  /-- The product of two states gives the tensor product. -/
  μIso : ∀ {X Y} (t : S.State X) (u : S.State Y), S.obj t ⊗ S.obj u ≅ S.obj (tensor t u)
  /-- The identity triangulates the trivial cylinder of the unit state. -/
  triangulates_unit : S.Triangulates (𝟙 _) unit unit (𝟙 _)
  /-- Products of triangulations triangulate products. -/
  triangulates_tensor : ∀ {X Y X' Y'} {f : X ⟶ Y} {g : X' ⟶ Y'} {t : S.State X}
    {u : S.State Y} {t' : S.State X'} {u' : S.State Y'} {m : S.obj t ⟶ S.obj u}
    {m' : S.obj t' ⟶ S.obj u'}, S.Triangulates f t u m → S.Triangulates g t' u' m' →
    S.Triangulates (f ⊗ₘ g) (tensor t t') (tensor u u')
      ((μIso t t').inv ≫ (m ⊗ₘ m') ≫ (μIso u u').hom)
  /-- Some reassociated cylinders triangulate the associator. -/
  triangulates_associator : ∀ {X Y Z} (t : S.State X) (u : S.State Y) (v : S.State Z),
    ∃ c d e, S.Triangulates (𝟙 X) t t c ∧ S.Triangulates (𝟙 Y) u u d ∧
      S.Triangulates (𝟙 Z) v v e ∧ S.Triangulates (α_ X Y Z).hom (tensor (tensor t u) v) (tensor t (tensor u v))
      ((μIso (tensor t u) v).inv ≫ (μIso t u).inv ▷ S.obj v ≫
        (α_ (S.obj t) (S.obj u) (S.obj v)).hom ≫ (c ⊗ₘ (d ⊗ₘ e)) ≫
          S.obj t ◁ (μIso u v).hom ≫ (μIso t (tensor u v)).hom)
  /-- Some cylinder beside the empty state triangulates the left unitor. -/
  triangulates_leftUnitor : ∀ {X} (t : S.State X),
    ∃ c, S.Triangulates (𝟙 X) t t c ∧ S.Triangulates (λ_ X).hom (tensor unit t) t
      ((μIso unit t).inv ≫ εIso.inv ▷ S.obj t ≫ (λ_ (S.obj t)).hom ≫ c)
  /-- Some cylinder beside the empty state triangulates the right unitor. -/
  triangulates_rightUnitor : ∀ {X} (t : S.State X),
    ∃ c, S.Triangulates (𝟙 X) t t c ∧ S.Triangulates (ρ_ X).hom (tensor t unit) t
      ((μIso t unit).inv ≫ S.obj t ◁ εIso.inv ≫ (ρ_ (S.obj t)).hom ≫ c)

namespace TensorData

variable {S} [MonoidalCategory D] (T : S.TensorData) {Z : B ⥤ D} (hZ : S.IsInvariant Z)

section Monoidal

variable [Z.Monoidal]

/-- The tensor data of the resolution of an invariant monoidal functor. -/
def tensorData : (resolution hZ).TensorData where
  unit := T.unit
  tensor := T.tensor
  εIso := Functor.Monoidal.εIso Z ≪≫ Z.mapIso T.εIso
  μIso t u := Functor.Monoidal.μIso Z _ _ ≪≫ Z.mapIso (T.μIso t u)
  proj_unit := by
    rw [StateResolution.proj, resolution_map hZ T.triangulates_unit, Z.map_id]
  map_tensor f g t u t' u' := by
    rw [resolution_map hZ (S.triangulates_chosenTriangulation f t u),
      resolution_map hZ (S.triangulates_chosenTriangulation g t' u'),
      resolution_map hZ (T.triangulates_tensor (S.triangulates_chosenTriangulation f t u)
        (S.triangulates_chosenTriangulation g t' u'))]
    dsimp
    simp only [Category.assoc, ← Z.map_comp, Iso.hom_inv_id_assoc]
    rw [Z.map_comp, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_hom, μ_natural_assoc]
  associativity {X Y W} t u v := by
    obtain ⟨c, d, e, hc, hd, he, h⟩ := T.triangulates_associator t u v
    rw [StateResolution.proj, StateResolution.proj, StateResolution.proj, resolution_map hZ hc,
      resolution_map hZ hd, resolution_map hZ he,
      resolution_map hZ h]
    dsimp
    simp
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, μ_natural, ← Category.id_comp (Z.map c),
      ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc]
  left_unitality {X} t := by
    obtain ⟨c, hc, h⟩ := T.triangulates_leftUnitor t
    rw [StateResolution.proj, resolution_map hZ hc, resolution_map hZ h]
    dsimp
    simp
  right_unitality {X} t := by
    obtain ⟨c, hc, h⟩ := T.triangulates_rightUnitor t
    rw [StateResolution.proj, resolution_map hZ hc, resolution_map hZ h]
    dsimp
    simp

variable [IsIdempotentComplete D]

/-- The value on an endomorphism of the unit is the value of the functor on any of its
triangulations. -/
theorem map_unit {f : 𝟙_ C ⟶ 𝟙_ C} {m : S.obj T.unit ⟶ S.obj T.unit}
    (h : S.Triangulates f T.unit T.unit m) :
    (T.tensorData hZ).unitIso.hom ≫ (resolution hZ).toFunctor.map f ≫
        (T.tensorData hZ).unitIso.inv =
      ε Z ≫ Z.map (T.εIso.hom ≫ m ≫ T.εIso.inv) ≫ η Z := by
  erw [StateResolution.map_inclusion_assoc (t := T.unit) (resolution hZ) f,
    resolution_map hZ h, StateResolution.TensorData.unitIso_hom_inclusion_assoc]
  simp [tensorData]

end Monoidal

variable [IsIdempotentComplete D] [BraidedCategory C] [BraidedCategory B] [BraidedCategory D]
  [Z.Braided]

/-- If some cylinders composed with the braiding triangulate the braiding, the functor of an
invariant braided functor is braided. -/
@[implicit_reducible]
def braided (h : ∀ {X Y : C} (t : S.State X) (u : S.State Y), ∃ c d,
      S.Triangulates (𝟙 X) t t c ∧ S.Triangulates (𝟙 Y) u u d ∧
      S.Triangulates (β_ X Y).hom (T.tensor t u) (T.tensor u t)
        ((T.μIso t u).inv ≫ (β_ (S.obj t) (S.obj u)).hom ≫ (d ⊗ₘ c) ≫ (T.μIso u t).hom)) :
    (resolution hZ).toFunctor.Braided :=
  (T.tensorData hZ).braided fun {X Y} t u => by
    obtain ⟨c, d, hc, hd, htri⟩ := h t u
    rw [StateResolution.proj, StateResolution.proj, resolution_map hZ hc, resolution_map hZ hd]
    erw [resolution_map hZ htri]
    dsimp [tensorData]
    simp

end TensorData

end TriangulationFamily

end DefectTQFT
