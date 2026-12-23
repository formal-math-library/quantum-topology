/-
The left adjoint of the forgetful functor from the Drinfeld centre given by conjugation coends,
and the comonoidal monad that it induces on the underlying category.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.Monad

/-!
# The free central object of a family of conjugation coends

Let `C` be a monoidal category with left duals and let `K V` be a conjugation coend of every
object `V`. Then `V ↦ (K V).center` is left adjoint to the forgetful functor from the Drinfeld
centre, which is strict monoidal. Morphisms of the centre out of a free object are determined by
their restriction along the inclusion `(K V).ι` (`ConjCoend.center_hom_ext`), and this gives the
monad and comonoidal laws of the central monad:

* `CentralMonad.freeMap`, `CentralMonad.counit`: the functoriality and the counit of the
  adjunction; they are `CentralMonad.map` and, at a free object, `CentralMonad.mu`.
* `CentralMonad.freeTensor`, `CentralMonad.freeUnit`: the morphisms of the centre that underlie
  the comonoidal structure `CentralMonad.comul`, `CentralMonad.comulUnit` of the central monad.
* `CentralMonad.map_comul`, `CentralMonad.mu_comul`,
  `CentralMonad.mu_comulUnit`: laws of a bimonad.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

namespace ConjCoend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- Two morphisms of the centre out of a conjugation coend agree if they agree on the included
object. -/
theorem center_hom_ext {V : C} (K : ConjCoend V) {Y : Center C} {φ ψ : K.center ⟶ Y}
    (h : K.ι ≫ φ.f = K.ι ≫ ψ.f) : φ = ψ := by
  rw [← K.lift_ι Y φ, ← K.lift_ι Y ψ, h]

/-- The inclusion followed by an induced morphism, with a morphism composed on the right. -/
theorem ι_lift_assoc {V : C} (K : ConjCoend V) (Y : Center C) (g : V ⟶ Y.1) {W : C}
    (h : Y.1 ⟶ W) : K.ι ≫ (K.lift Y g).f ≫ h = g ≫ h := by
  rw [← Category.assoc, K.ι_lift]

/-- An induced morphism of the centre on the universal family: the morphism that induces it,
followed by the half-braiding of the target. -/
theorem u_lift {V : C} (K : ConjCoend V) (Y : Center C) (g : V ⟶ Y.1) (Z : C) :
    K.u Z ≫ Z ◁ (K.lift Y g).f = g ▷ Z ≫ (Y.2.β Z).hom :=
  K.u_desc₀ _ (lift_natural Y g) Z

end ConjCoend

namespace CentralMonad

open ConjCoend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

variable (K : ∀ V : C, ConjCoend V)

/-- The free central object is functorial. -/
noncomputable def freeMap {V W : C} (f : V ⟶ W) : (K V).center ⟶ (K W).center where
  f := map K f
  comm U := map_β K f U

/-- The inclusion is natural. -/
@[reassoc]
theorem ι_freeMap {V W : C} (f : V ⟶ W) : (K V).ι ≫ (freeMap K f).f = f ≫ (K W).ι :=
  (ι_naturality K f).symm

/-- The free map of an identity is the identity. -/
@[simp]
theorem freeMap_id (V : C) : freeMap K (𝟙 V) = 𝟙 (K V).center := by
  apply center_hom_ext
  simp [ι_freeMap]

/-- The free map of a composite is the composite of the free maps. -/
@[reassoc]
theorem freeMap_comp {U V W : C} (f : U ⟶ V) (g : V ⟶ W) :
    freeMap K (f ≫ g) = freeMap K f ≫ freeMap K g := by
  apply center_hom_ext
  rw [ι_freeMap, Center.comp_f, ι_freeMap_assoc, ι_freeMap, Category.assoc]

/-- The counit at a central object `Y`: the morphism of the centre from the free object on the
underlying object of `Y` to `Y` that restricts to the identity. -/
noncomputable def counit (Y : Center C) : (K Y.1).center ⟶ Y :=
  (K Y.1).lift Y (𝟙 Y.1)

/-- The inclusion followed by the counit is the identity. -/
@[reassoc (attr := simp)]
theorem ι_counit (Y : Center C) : (K Y.1).ι ≫ (counit K Y).f = 𝟙 Y.1 :=
  (K Y.1).ι_lift _ _

/-- The counit is natural. -/
@[reassoc]
theorem freeMap_counit {Y Y' : Center C} (φ : Y ⟶ Y') :
    freeMap K φ.f ≫ counit K Y' = counit K Y ≫ φ := by
  apply center_hom_ext
  simp [ι_freeMap_assoc]

/-- The morphism of the centre that underlies the comonoidal structure map at `V`, `W`. -/
noncomputable def freeTensor (V W : C) : (K (V ⊗ W)).center ⟶ (K V).center ⊗ (K W).center :=
  (K (V ⊗ W)).lift _ ((K V).ι ⊗ₘ (K W).ι)

/-- The comonoidal structure map restricts to the tensor product of the inclusions: the unit of
the central monad is comonoidal. -/
@[reassoc]
theorem ι_freeTensor (V W : C) :
    (K (V ⊗ W)).ι ≫ (freeTensor K V W).f = (K V).ι ⊗ₘ (K W).ι :=
  (K (V ⊗ W)).ι_lift _ _

/-- The morphism of the centre that underlies the comonoidal structure map at the unit. -/
noncomputable def freeUnit : (K (𝟙_ C)).center ⟶ 𝟙_ (Center C) :=
  (K (𝟙_ C)).lift _ (𝟙 (𝟙_ C))

/-- The counital structure map restricts to the identity of the unit. -/
@[reassoc]
theorem ι_freeUnit : (K (𝟙_ C)).ι ≫ (freeUnit K).f = 𝟙 (𝟙_ C) :=
  (K (𝟙_ C)).ι_lift _ _

/-- The comonoidal structure map is natural. -/
@[reassoc]
theorem freeMap_freeTensor {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    freeMap K (f ⊗ₘ g) ≫ freeTensor K V' W' =
      freeTensor K V W ≫ (freeMap K f ⊗ₘ freeMap K g) := by
  apply center_hom_ext
  simp only [Center.comp_f, Center.tensor_f]
  rw [ι_freeMap_assoc, ι_freeTensor]
  erw [ι_freeTensor_assoc]
  erw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    ι_freeMap, ι_freeMap]

/-- The counit is comonoidal. -/
theorem freeTensor_counit (X Y : Center C) :
    freeTensor K X.1 Y.1 ≫ (counit K X ⊗ₘ counit K Y) = counit K (X ⊗ Y) := by
  apply center_hom_ext
  simp only [Center.comp_f, Center.tensor_f]
  erw [ι_freeTensor_assoc, MonoidalCategory.tensorHom_comp_tensorHom, ι_counit, ι_counit,
    id_tensorHom_id, ι_counit K (X ⊗ Y)]
  rfl

/-- The free map is the action of the monad on the morphism. -/
theorem freeMap_f {V W : C} (f : V ⟶ W) : (freeMap K f).f = map K f := rfl

/-- At a free object the counit is the multiplication of the monad. -/
theorem counit_center_f (V : C) : (counit K (K V).center).f = mu K V := by
  apply hom_ext₀
  intro Z
  rw [u_mu]
  erw [u_lift, id_whiskerRight, Category.id_comp]
  rfl

/-- The comonoidal structure map `T (V ⊗ W) ⟶ T V ⊗ T W` of the central monad. -/
noncomputable def comul (V W : C) : (K (V ⊗ W)).T ⟶ (K V).T ⊗ (K W).T :=
  (freeTensor K V W).f

/-- The counital structure map `T 𝟙 ⟶ 𝟙` of the central monad. -/
noncomputable def comulUnit : (K (𝟙_ C)).T ⟶ 𝟙_ C :=
  (freeUnit K).f

/-- The comonoidal structure map on the universal family: the two universal families, one after
the other. -/
theorem u_comul (V W Y : C) :
    (K (V ⊗ W)).u Y ≫ Y ◁ comul K V W =
      (α_ V W Y).hom ≫ V ◁ (K W).u Y ≫ (α_ V Y (K W).T).inv ≫ (K V).u Y ▷ (K W).T ≫
        (α_ Y (K V).T (K W).T).hom := by
  refine ((K (V ⊗ W)).u_lift _ _ Y).trans ?_
  erw [Center.tensor_β]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    halfBraiding_β_hom, tensorHom_def]
  calc
    _ = (K V).ι ▷ W ▷ Y ≫ (α_ _ _ _).hom ≫
          (K V).T ◁ ((K W).ι ▷ Y ≫ (K W).β Y) ≫
            (α_ _ _ _).inv ≫ (K V).β Y ▷ (K W).T ≫ (α_ _ _ _).hom := by monoidal
    _ = (α_ V W Y).hom ≫ ((K V).ι ▷ (W ⊗ Y) ≫ (K V).T ◁ (K W).u Y) ≫
            (α_ _ _ _).inv ≫ (K V).β Y ▷ (K W).T ≫ (α_ _ _ _).hom := by
      rw [ι_β]; monoidal
    _ = (α_ V W Y).hom ≫ V ◁ (K W).u Y ≫ (α_ _ _ _).inv ≫
          ((K V).ι ▷ Y ≫ (K V).β Y) ▷ (K W).T ≫ (α_ _ _ _).hom := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ι_β]

/-- The counital structure map on the universal family is the unit constraint. -/
theorem u_comulUnit (Y : C) :
    (K (𝟙_ C)).u Y ≫ Y ◁ comulUnit K = (λ_ Y).hom ≫ (ρ_ Y).inv := by
  refine ((K (𝟙_ C)).u_lift _ _ Y).trans ?_
  erw [id_whiskerRight, Category.id_comp, Center.tensorUnit_β]
  rfl

/-- The comonoidal structure map is natural. -/
@[reassoc]
theorem map_comul {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    map K (f ⊗ₘ g) ≫ comul K V' W' = comul K V W ≫ (map K f ⊗ₘ map K g) :=
  congrArg Center.Hom.f (freeMap_freeTensor K f g)

/-- The unit of the central monad is comonoidal. -/
@[reassoc]
theorem ι_comul (V W : C) : (K (V ⊗ W)).ι ≫ comul K V W = (K V).ι ⊗ₘ (K W).ι :=
  ι_freeTensor K V W

/-- The unit of the central monad is counital. -/
@[reassoc]
theorem ι_comulUnit : (K (𝟙_ C)).ι ≫ comulUnit K = 𝟙 (𝟙_ C) :=
  ι_freeUnit K

/-- The multiplication of the central monad is comonoidal. -/
theorem mu_comul (V W : C) :
    mu K (V ⊗ W) ≫ comul K V W =
      map K (comul K V W) ≫ comul K (K V).T (K W).T ≫ (mu K V ⊗ₘ mu K W) := by
  have h := congrArg Center.Hom.f (freeMap_counit K (freeTensor K V W))
  have h' := congrArg Center.Hom.f (freeTensor_counit K (K V).center (K W).center)
  simp only [Center.comp_f, Center.tensor_f, counit_center_f] at h h'
  erw [← h'] at h
  exact h.symm

/-- The multiplication of the central monad is counital. -/
theorem mu_comulUnit :
    mu K (𝟙_ C) ≫ comulUnit K = map K (comulUnit K) ≫ comulUnit K := by
  have h := congrArg Center.Hom.f (freeMap_counit K (freeUnit K))
  simp only [Center.comp_f, counit_center_f] at h
  exact h.symm

end CentralMonad

end CategoryTheory
