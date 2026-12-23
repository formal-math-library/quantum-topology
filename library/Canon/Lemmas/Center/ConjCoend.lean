/-
The universal property of the object `⨁ᵢ Xᵢ* ⊗ V ⊗ Xᵢ`, and its formal consequences.
-/
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Canon.Lemmas.Center.LaxHalfBraiding

/-!
# Conjugation coends

Let `V` be an object of a monoidal category `C`. A *conjugation coend* of `V` is an object `T`
with morphisms `u Z : V ⊗ Z ⟶ Z ⊗ T`, natural in `Z`, through which every natural family
`(V ⊗ Z) ⊗ A ⟶ Z ⊗ W` factors by a unique morphism `T ⊗ A ⟶ W`. When `C` has right duals this
says that `T` is the coend of `Z ↦ Zᘁ ⊗ V ⊗ Z`, in a form that is stable under tensoring with
an object `A` on the right; no duals occur in the definition.

Everything in this file is formal:

* `ConjCoend.β`, `ConjCoend.laxHalfBraiding`: the object `T` has a unique family
  `β U : T ⊗ U ⟶ U ⊗ T` turning `u Z` into `u (Z ⊗ U)`; it is natural, multiplicative and
  trivial at the unit.
* `ConjCoend.center`: when `C` has left duals, `T` with `β` is an object of the Drinfeld centre.
* `ConjCoend.homEquiv`: morphisms of the centre from that object to `Y` are the morphisms
  `V ⟶ Y.1` of `C`, so the conjugation coend is the value at `V` of a left adjoint of the
  forgetful functor from the centre.

The existence of conjugation coends in a split semisimple category is a separate matter.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A conjugation coend of `V`: an object `T` with morphisms `u Z : V ⊗ Z ⟶ Z ⊗ T`, natural in
`Z`, universal in the strong sense that for all objects `A`, `W` every family
`(V ⊗ Z) ⊗ A ⟶ Z ⊗ W` natural in `Z` factors through `u` by a unique morphism `T ⊗ A ⟶ W`. -/
structure ConjCoend (V : C) where
  /-- The underlying object. -/
  T : C
  /-- The universal family. -/
  u : ∀ Z : C, V ⊗ Z ⟶ Z ⊗ T
  u_natural : ∀ {Z Z' : C} (f : Z ⟶ Z'), V ◁ f ≫ u Z' = u Z ≫ f ▷ T
  hom_ext : ∀ {A W : C} (g g' : T ⊗ A ⟶ W),
    (∀ Z, u Z ▷ A ≫ (α_ Z T A).hom ≫ Z ◁ g = u Z ▷ A ≫ (α_ Z T A).hom ≫ Z ◁ g') → g = g'
  exists_desc : ∀ {A W : C} (ν : ∀ Z, (V ⊗ Z) ⊗ A ⟶ Z ⊗ W),
    (∀ {Z Z' : C} (f : Z ⟶ Z'), (V ◁ f) ▷ A ≫ ν Z' = ν Z ≫ f ▷ W) →
    ∃ g : T ⊗ A ⟶ W, ∀ Z, u Z ▷ A ≫ (α_ Z T A).hom ≫ Z ◁ g = ν Z

namespace ConjCoend

variable {V : C} (K : ConjCoend V)

/-- Naturality of the universal family, with a morphism composed on the right. -/
theorem u_natural_assoc {Z Z' : C} (f : Z ⟶ Z') {W : C} (h : Z' ⊗ K.T ⟶ W) :
    V ◁ f ≫ K.u Z' ≫ h = K.u Z ≫ f ▷ K.T ≫ h := by
  rw [← Category.assoc, K.u_natural, Category.assoc]

/-- The morphism `T ⊗ A ⟶ W` induced by a natural family `(V ⊗ Z) ⊗ A ⟶ Z ⊗ W`. -/
noncomputable def desc {A W : C} (ν : ∀ Z, (V ⊗ Z) ⊗ A ⟶ Z ⊗ W)
    (hν : ∀ {Z Z' : C} (f : Z ⟶ Z'), (V ◁ f) ▷ A ≫ ν Z' = ν Z ≫ f ▷ W) : K.T ⊗ A ⟶ W :=
  (K.exists_desc ν hν).choose

/-- The induced morphism factors the family it is induced by. -/
@[reassoc]
theorem u_desc {A W : C} (ν : ∀ Z, (V ⊗ Z) ⊗ A ⟶ Z ⊗ W)
    (hν : ∀ {Z Z' : C} (f : Z ⟶ Z'), (V ◁ f) ▷ A ≫ ν Z' = ν Z ≫ f ▷ W) (Z : C) :
    K.u Z ▷ A ≫ (α_ Z K.T A).hom ≫ Z ◁ K.desc ν hν = ν Z :=
  (K.exists_desc ν hν).choose_spec Z

/-- The family `u (Z ⊗ U)` is natural in `Z`. -/
theorem u_tensor_natural (U : C) {Z Z' : C} (f : Z ⟶ Z') :
    (V ◁ f) ▷ U ≫ (α_ V Z' U).hom ≫ K.u (Z' ⊗ U) ≫ (α_ Z' U K.T).hom =
      ((α_ V Z U).hom ≫ K.u (Z ⊗ U) ≫ (α_ Z U K.T).hom) ≫ f ▷ (U ⊗ K.T) := by
  rw [associator_naturality_middle_assoc, K.u_natural_assoc]
  simp

/-- The component at `U` of the half-braiding of a conjugation coend. -/
noncomputable def β (U : C) : K.T ⊗ U ⟶ U ⊗ K.T :=
  K.desc (fun Z => (α_ V Z U).hom ≫ K.u (Z ⊗ U) ≫ (α_ Z U K.T).hom) (K.u_tensor_natural U)

/-- The defining property of the half-braiding: it turns `u Z` into `u (Z ⊗ U)`. -/
@[reassoc]
theorem u_β (Z U : C) :
    K.u Z ▷ U ≫ (α_ Z K.T U).hom ≫ Z ◁ K.β U =
      (α_ V Z U).hom ≫ K.u (Z ⊗ U) ≫ (α_ Z U K.T).hom :=
  K.u_desc _ (K.u_tensor_natural U) Z

/-- The half-braiding of a conjugation coend is natural in the object it passes. -/
theorem β_natural {U U' : C} (f : U ⟶ U') : K.T ◁ f ≫ K.β U' = K.β U ≫ f ▷ K.T := by
  apply K.hom_ext
  intro Z
  calc
    _ = 𝟙 _ ⊗≫ (K.u Z ▷ U ≫ (Z ⊗ K.T) ◁ f) ⊗≫ Z ◁ K.β U' := by monoidal
    _ = 𝟙 _ ⊗≫ (V ⊗ Z) ◁ f ⊗≫ (K.u Z ▷ U' ≫ (α_ Z K.T U').hom ≫ Z ◁ K.β U') := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ (Z ◁ f) ≫ K.u (Z ⊗ U')) ⊗≫ 𝟙 _ := by
      rw [K.u_β]; monoidal
    _ = 𝟙 _ ⊗≫ ((α_ V Z U).hom ≫ K.u (Z ⊗ U) ≫ (α_ Z U K.T).hom) ⊗≫ Z ◁ f ▷ K.T := by
      rw [K.u_natural]; monoidal
    _ = 𝟙 _ ⊗≫ (K.u Z ▷ U ≫ (α_ Z K.T U).hom ≫ Z ◁ K.β U) ⊗≫ Z ◁ f ▷ K.T := by
      rw [K.u_β]
    _ = _ := by monoidal

/-- The universal family at `Z ⊗ 𝟙` in terms of its value at `Z`. -/
theorem u_unit (Z : C) :
    K.u (Z ⊗ 𝟙_ C) = V ◁ (ρ_ Z).hom ≫ K.u Z ≫ (ρ_ Z).inv ▷ K.T := by
  rw [K.u_natural_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

/-- The half-braiding of a conjugation coend at the unit object is the unit constraint. -/
theorem β_unit : K.β (𝟙_ C) = (ρ_ K.T).hom ≫ (λ_ K.T).inv := by
  apply K.hom_ext
  intro Z
  rw [K.u_β, K.u_unit]
  monoidal

/-- The universal family at `Z ⊗ (U ⊗ U')` in terms of its value at `(Z ⊗ U) ⊗ U'`. -/
theorem u_assoc (Z U U' : C) :
    K.u (Z ⊗ (U ⊗ U')) =
      V ◁ (α_ Z U U').inv ≫ K.u ((Z ⊗ U) ⊗ U') ≫ (α_ Z U U').hom ▷ K.T := by
  rw [K.u_natural_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- The half-braiding of a conjugation coend at a tensor product is the composite of the
half-braidings at the factors. -/
theorem β_monoidal (U U' : C) :
    K.β (U ⊗ U') =
      (α_ _ _ _).inv ≫ K.β U ▷ U' ≫ (α_ _ _ _).hom ≫ U ◁ K.β U' ≫ (α_ _ _ _).inv := by
  apply K.hom_ext
  intro Z
  symm
  calc
    _ = 𝟙 _ ⊗≫ (K.u Z ▷ U ≫ (α_ Z K.T U).hom ≫ Z ◁ K.β U) ▷ U' ⊗≫
          (Z ⊗ U) ◁ K.β U' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (K.u (Z ⊗ U) ▷ U' ≫ (α_ (Z ⊗ U) K.T U').hom ≫ (Z ⊗ U) ◁ K.β U') ⊗≫ 𝟙 _ := by
      rw [K.u_β]; monoidal
    _ = 𝟙 _ ⊗≫ K.u ((Z ⊗ U) ⊗ U') ⊗≫ 𝟙 _ := by
      rw [K.u_β]; monoidal
    _ = _ := by
      rw [K.u_β, K.u_assoc]; monoidal

/-- The lax half-braiding of a conjugation coend. -/
noncomputable def laxHalfBraiding : LaxHalfBraiding K.T where
  β := K.β
  monoidal := K.β_monoidal
  naturality := K.β_natural
  unit := K.β_unit

/-- The inclusion of `V` into its conjugation coend: the component of `u` at the unit. -/
def ι : V ⟶ K.T :=
  (ρ_ V).inv ≫ K.u (𝟙_ C) ≫ (λ_ K.T).hom

/-- `u Z` is the inclusion of `V` followed by the half-braiding. -/
theorem ι_β (Z : C) : K.ι ▷ Z ≫ K.β Z = K.u Z := by
  have h := K.u_β (𝟙_ C) Z
  have n : K.u (𝟙_ C ⊗ Z) = V ◁ (λ_ Z).hom ≫ K.u Z ≫ (λ_ Z).inv ▷ K.T := by
    rw [K.u_natural_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  rw [n] at h
  dsimp only [ι]
  calc
    _ = 𝟙 _ ⊗≫ (K.u (𝟙_ C) ▷ Z ≫ (α_ (𝟙_ C) K.T Z).hom ≫ 𝟙_ C ◁ K.β Z) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

/-- Morphisms out of a conjugation coend are determined by their composites with `u`. -/
theorem hom_ext₀ {W : C} (f f' : K.T ⟶ W) (h : ∀ Z, K.u Z ≫ Z ◁ f = K.u Z ≫ Z ◁ f') :
    f = f' := by
  have : (ρ_ K.T).hom ≫ f = (ρ_ K.T).hom ≫ f' := by
    apply K.hom_ext
    intro Z
    calc
      _ = 𝟙 _ ⊗≫ (K.u Z ≫ Z ◁ f) := by monoidal
      _ = 𝟙 _ ⊗≫ (K.u Z ≫ Z ◁ f') := by rw [h]
      _ = _ := by monoidal
  exact (cancel_epi _).mp this

/-- A natural family `V ⊗ Z ⟶ Z ⊗ W` gives a natural family `(V ⊗ Z) ⊗ 𝟙 ⟶ Z ⊗ W`. -/
theorem desc₀_natural {W : C} (ν : ∀ Z, V ⊗ Z ⟶ Z ⊗ W)
    (hν : ∀ {Z Z' : C} (f : Z ⟶ Z'), V ◁ f ≫ ν Z' = ν Z ≫ f ▷ W) {Z Z' : C} (f : Z ⟶ Z') :
    (V ◁ f) ▷ 𝟙_ C ≫ (ρ_ (V ⊗ Z')).hom ≫ ν Z' = ((ρ_ (V ⊗ Z)).hom ≫ ν Z) ≫ f ▷ W := by
  rw [rightUnitor_naturality_assoc, hν, Category.assoc]

/-- The morphism `T ⟶ W` induced by a natural family `V ⊗ Z ⟶ Z ⊗ W`. -/
noncomputable def desc₀ {W : C} (ν : ∀ Z, V ⊗ Z ⟶ Z ⊗ W)
    (hν : ∀ {Z Z' : C} (f : Z ⟶ Z'), V ◁ f ≫ ν Z' = ν Z ≫ f ▷ W) : K.T ⟶ W :=
  (ρ_ K.T).inv ≫ K.desc (fun Z => (ρ_ (V ⊗ Z)).hom ≫ ν Z) (desc₀_natural ν hν)

/-- The morphism induced by a natural family `V ⊗ Z ⟶ Z ⊗ W` factors that family. -/
theorem u_desc₀ {W : C} (ν : ∀ Z, V ⊗ Z ⟶ Z ⊗ W)
    (hν : ∀ {Z Z' : C} (f : Z ⟶ Z'), V ◁ f ≫ ν Z' = ν Z ≫ f ▷ W) (Z : C) :
    K.u Z ≫ Z ◁ K.desc₀ ν hν = ν Z := by
  have h := K.u_desc (fun Z => (ρ_ (V ⊗ Z)).hom ≫ ν Z) (desc₀_natural ν hν) Z
  dsimp only [desc₀]
  calc
    _ = (ρ_ (V ⊗ Z)).inv ≫ (K.u Z ▷ 𝟙_ C ≫ (α_ Z K.T (𝟙_ C)).hom ≫
          Z ◁ K.desc (fun Z => (ρ_ (V ⊗ Z)).hom ≫ ν Z) (desc₀_natural ν hν)) := by
      monoidal
    _ = _ := by rw [h]; simp

/-- A natural family built from a morphism `V ⟶ Y` and the half-braiding of `Y`. -/
theorem lift_natural (Y : Center C) (g : V ⟶ Y.1) {Z Z' : C} (f : Z ⟶ Z') :
    V ◁ f ≫ g ▷ Z' ≫ (Y.2.β Z').hom = (g ▷ Z ≫ (Y.2.β Z).hom) ≫ f ▷ Y.1 := by
  rw [whisker_exchange_assoc, Y.2.naturality, Category.assoc]

section Center

variable [LeftRigidCategory C]

/-- The half-braiding of a conjugation coend in a category with left duals. -/
noncomputable def halfBraiding : HalfBraiding K.T :=
  K.laxHalfBraiding.toHalfBraiding

/-- The conjugation coend as an object of the Drinfeld centre. -/
@[reducible]
noncomputable def center : Center C :=
  ⟨K.T, K.halfBraiding⟩

/-- The components of the half-braiding of a conjugation coend are the morphisms `β`. -/
@[simp]
theorem halfBraiding_β_hom (U : C) : (K.halfBraiding.β U).hom = K.β U := rfl

/-- The morphism of the centre from the conjugation coend of `V` to `Y` induced by a morphism
`V ⟶ Y.1` of `C`. -/
noncomputable def lift (Y : Center C) (g : V ⟶ Y.1) : K.center ⟶ Y where
  f := K.desc₀ (fun Z => g ▷ Z ≫ (Y.2.β Z).hom) (lift_natural Y g)
  comm U := by
    apply K.hom_ext
    intro Z
    have h := K.u_desc₀ (fun Z => g ▷ Z ≫ (Y.2.β Z).hom) (lift_natural Y g)
    set φ := K.desc₀ (fun Z => g ▷ Z ≫ (Y.2.β Z).hom) (lift_natural Y g) with hφ
    have hm := Y.2.monoidal Z U
    calc
      _ = 𝟙 _ ⊗≫ (K.u Z ≫ Z ◁ φ) ▷ U ⊗≫ Z ◁ (Y.2.β U).hom := by
        monoidal
      _ = 𝟙 _ ⊗≫ g ▷ Z ▷ U ⊗≫ ((α_ Y.1 Z U).inv ≫ (Y.2.β Z).hom ▷ U ≫ (α_ Z Y.1 U).hom ≫
            Z ◁ (Y.2.β U).hom ≫ (α_ Z U Y.1).inv) ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
      _ = 𝟙 _ ⊗≫ (g ▷ (Z ⊗ U) ≫ (Y.2.β (Z ⊗ U)).hom) ⊗≫ 𝟙 _ := by
        rw [← hm]; monoidal
      _ = 𝟙 _ ⊗≫ (K.u (Z ⊗ U) ≫ (Z ⊗ U) ◁ φ) ⊗≫ 𝟙 _ := by
        rw [h]
      _ = 𝟙 _ ⊗≫ ((α_ V Z U).hom ≫ K.u (Z ⊗ U) ≫ (α_ Z U K.T).hom) ⊗≫ Z ◁ U ◁ φ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (K.u Z ▷ U ≫ (α_ Z K.T U).hom ≫ Z ◁ K.β U) ⊗≫ Z ◁ U ◁ φ := by
        rw [K.u_β]
      _ = _ := by
        simp only [halfBraiding_β_hom]; monoidal

/-- Restricting the induced morphism along the inclusion of `V` gives back the morphism. -/
theorem ι_lift (Y : Center C) (g : V ⟶ Y.1) : K.ι ≫ (K.lift Y g).f = g := by
  have h := K.u_desc₀ (fun Z => g ▷ Z ≫ (Y.2.β Z).hom) (lift_natural Y g) (𝟙_ C)
  dsimp only [lift, ι]
  calc
    _ = (ρ_ V).inv ≫ (K.u (𝟙_ C) ≫ 𝟙_ C ◁ K.desc₀ _ (lift_natural Y g)) ≫ (λ_ Y.1).hom := by
      monoidal
    _ = _ := by
      rw [h, HalfBraiding.β_unit_hom]; monoidal

/-- A morphism of the centre out of the conjugation coend is induced by its restriction
to `V`. -/
theorem lift_ι (Y : Center C) (φ : K.center ⟶ Y) : K.lift Y (K.ι ≫ φ.f) = φ := by
  ext
  apply K.hom_ext₀
  intro Z
  dsimp only [lift]
  rw [K.u_desc₀]
  have hc := φ.comm Z
  simp only [halfBraiding_β_hom] at hc
  rw [comp_whiskerRight, Category.assoc, hc, ← Category.assoc, K.ι_β]

/-- Morphisms of the centre from the conjugation coend of `V` to `Y` correspond to morphisms
`V ⟶ Y.1` of `C`: the conjugation coend is the value at `V` of a left adjoint of the forgetful
functor. -/
noncomputable def homEquiv (Y : Center C) : (K.center ⟶ Y) ≃ (V ⟶ Y.1) where
  toFun φ := K.ι ≫ φ.f
  invFun g := K.lift Y g
  left_inv φ := K.lift_ι Y φ
  right_inv g := K.ι_lift Y g

end Center

end ConjCoend

end CategoryTheory
