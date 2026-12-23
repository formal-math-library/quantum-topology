import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.Lemmas.RepresentationTheory.FinDimTensor

/-!
# The `Repr(G)`-enriched category of a category with an action of `Rep(G)`

Let `G` be a finite group, `k` a field and `D` a `k`-linear category on which the monoidal category
`Rep(G) = Rep.FinDim k G` of finite-dimensional representations acts.

* `CategoryTheory.repEnrichedCategory`: the category `D̄` enriched over `Repr(G) = Rep k G` with
  the objects of `D` and the hom-objects `Hom(X, Y) = Hom_D(k[G] ⊗ X, Y)`, on which `G` acts
  through the right translations of `k[G]`.

When `|G|` is invertible in `k`, the hom-object `Hom(X, Y)` represents `V ↦ Hom_D(V ⊗ X, Y)` on
`Rep(G)`, its invariants are the morphisms `X ⟶ Y` of `D`, and the identities and the composition
are the ones that the representing isomorphisms induce; see
`Canon.CategoryTheory.Monoidal.Fusion.RepEnrichedCategory.Sanity`.
-/

noncomputable section

universe u u₁

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction
open scoped TensorProduct

namespace Rep.FinDim

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

/-- The left regular representation `k[G]` as an object of `Rep(G)`. -/
abbrev leftRegular : FinDim k G :=
  ⟨Rep.leftRegular k G, inferInstanceAs (Module.Finite k (MonoidAlgebra k G))⟩

variable {k G}

/-- The morphism `k[G] ⟶ V` of `Rep(G)` that sends the unit of `k[G]` to `v`, so `g ↦ g • v`. -/
def regularHom (V : FinDim k G) (v : V.obj) : leftRegular k G ⟶ V :=
  ObjectProperty.homMk (Rep.leftRegularHom V.obj v)

theorem regularHom_hom_single (V : FinDim k G) (v : V.obj) (g : G) :
    (regularHom V v).hom.hom (MonoidAlgebra.single g 1) = V.obj.ρ g v := by
  simp [regularHom]

theorem regularHom_hom_one (V : FinDim k G) (v : V.obj) :
    (regularHom V v).hom.hom (MonoidAlgebra.single 1 1) = v := by
  rw [regularHom_hom_single]
  simp

theorem hom_ext_leftRegular {V : FinDim k G} {f f' : leftRegular k G ⟶ V}
    (h : f.hom.hom (MonoidAlgebra.single 1 1) = f'.hom.hom (MonoidAlgebra.single 1 1)) :
    f = f' :=
  ObjectProperty.hom_ext _ ((Rep.leftRegularHomEquiv V.obj).injective h)

theorem regularHom_comp {V W : FinDim k G} (v : V.obj) (f : V ⟶ W) :
    regularHom V v ≫ f = regularHom W (f.hom.hom v) := by
  apply hom_ext_leftRegular
  rw [regularHom_hom_one, comp_hom_apply, regularHom_hom_one]

variable (k G)

/-- The coalgebra `k[G]` of `Rep(G)` with its right translations: the left regular
representation, the comultiplication `g ↦ g ⊗ g`, the counit `g ↦ 1` and, for every `g : G`, the
right translation `x ↦ x g`. -/
abbrev regularCoalgebra :
    (R : FinDim k G) × (R ⟶ R ⊗ R) × (R ⟶ 𝟙_ (FinDim k G)) × (G → (R ⟶ R)) :=
  ⟨leftRegular k G,
    regularHom (leftRegular k G ⊗ leftRegular k G)
      ((MonoidAlgebra.single 1 1 : MonoidAlgebra k G) ⊗ₜ[k]
        (MonoidAlgebra.single 1 1 : MonoidAlgebra k G)),
    regularHom (𝟙_ (FinDim k G)) (1 : k),
    fun g => regularHom (leftRegular k G) (MonoidAlgebra.single g 1 : MonoidAlgebra k G)⟩

/-- The object of the regular coalgebra: `k[G]`. -/
abbrev regular : FinDim k G :=
  (regularCoalgebra k G).1

/-- The comultiplication `g ↦ g ⊗ g` of `k[G]`. -/
abbrev regularComul : regular k G ⟶ regular k G ⊗ regular k G :=
  (regularCoalgebra k G).2.1

/-- The counit `g ↦ 1` of `k[G]`. -/
abbrev regularCounit : regular k G ⟶ 𝟙_ (FinDim k G) :=
  (regularCoalgebra k G).2.2.1

variable {G} in
/-- The right translation `x ↦ x g` of `k[G]`. -/
abbrev regularTranslation (g : G) : regular k G ⟶ regular k G :=
  (regularCoalgebra k G).2.2.2 g

variable {G}

theorem regularTranslation_one : regularTranslation k (1 : G) = 𝟙 _ := by
  apply hom_ext_leftRegular
  exact regularHom_hom_one _ _

theorem regularTranslation_mul (g h : G) :
    regularTranslation k (g * h) = regularTranslation k g ≫ regularTranslation k h := by
  change regularHom _ _ = regularHom _ _ ≫ regularHom _ _
  rw [regularHom_comp, regularHom_hom_single]
  simp

theorem regularTranslation_comul (g : G) :
    regularTranslation k g ≫ regularComul k G =
      regularComul k G ≫ (regularTranslation k g ⊗ₘ regularTranslation k g) := by
  change regularHom _ _ ≫ regularHom _ _ = regularHom _ _ ≫ (regularHom _ _ ⊗ₘ regularHom _ _)
  rw [regularHom_comp, regularHom_comp, regularHom_hom_single, tensorHom_hom_tmul,
    regularHom_hom_one]
  congr 1
  simp

theorem regularTranslation_counit (g : G) :
    regularTranslation k g ≫ regularCounit k G = regularCounit k G := by
  change regularHom _ _ ≫ regularHom _ _ = regularHom _ _
  rw [regularHom_comp, regularHom_hom_single]
  simp

variable (G)

theorem regularComul_coassoc :
    regularComul k G ≫ regularComul k G ▷ regular k G ≫ (α_ _ _ _).hom =
      regularComul k G ≫ regular k G ◁ regularComul k G := by
  change regularHom _ _ ≫ regularHom _ _ ▷ _ ≫ _ = regularHom _ _ ≫ _ ◁ regularHom _ _
  rw [regularHom_comp, regularHom_comp, comp_hom_apply, whiskerRight_hom_tmul,
    whiskerLeft_hom_tmul, regularHom_hom_one, associator_hom_hom_tmul]

theorem regularComul_counit_left :
    regularComul k G ≫ regularCounit k G ▷ regular k G = (λ_ _).inv := by
  apply hom_ext_leftRegular
  change ((regularHom _ _ ≫ regularHom _ _ ▷ _ : leftRegular k G ⟶ _)).hom.hom _ = _
  rw [regularHom_comp, regularHom_hom_one, whiskerRight_hom_tmul, regularHom_hom_one,
    leftUnitor_inv_hom_apply]

theorem regularComul_counit_right :
    regularComul k G ≫ regular k G ◁ regularCounit k G = (ρ_ _).inv := by
  apply hom_ext_leftRegular
  change ((regularHom _ _ ≫ _ ◁ regularHom _ _ : leftRegular k G ⟶ _)).hom.hom _ = _
  rw [regularHom_comp, regularHom_hom_one, whiskerLeft_hom_tmul, regularHom_hom_one,
    rightUnitor_inv_hom_apply]

end Rep.FinDim

namespace CategoryTheory

open Rep.FinDim

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{u} D] [MonoidalLeftAction (Rep.FinDim k G) D]

/-- The composite of `a : k[G] ⊗ X ⟶ Y` and `b : k[G] ⊗ Y ⟶ Z` in the enriched category:
`k[G] ⊗ X ⟶ (k[G] ⊗ k[G]) ⊗ X ≅ k[G] ⊗ (k[G] ⊗ X) ⟶ k[G] ⊗ Y ⟶ Z`, through the comultiplication
of `k[G]`. -/
def repEnrichedCompHom {X Y Z : D} (a : regular k G ⊙ₗ X ⟶ Y) (b : regular k G ⊙ₗ Y ⟶ Z) :
    regular k G ⊙ₗ X ⟶ Z :=
  regularComul k G ⊵ₗ X ≫ (αₗ (regular k G) (regular k G) X).hom ≫ regular k G ⊴ₗ a ≫ b

/-- The identity of `X` in the enriched category: `k[G] ⊗ X ⟶ 𝟙 ⊗ X ≅ X`, through the counit of
`k[G]`. -/
def repEnrichedIdHom (X : D) : regular k G ⊙ₗ X ⟶ X :=
  regularCounit k G ⊵ₗ X ≫ (λₗ X).hom

@[reassoc]
theorem regularTranslation_actionHomLeft_comul (g : G) (X : D) :
    regularTranslation k g ⊵ₗ X ≫ regularComul k G ⊵ₗ X ≫
        (αₗ (regular k G) (regular k G) X).hom =
      regularComul k G ⊵ₗ X ≫ (αₗ (regular k G) (regular k G) X).hom ≫
        regular k G ⊴ₗ regularTranslation k g ⊵ₗ X ≫
          regularTranslation k g ⊵ₗ (regular k G ⊙ₗ X) := by
  rw [← comp_actionHomLeft_assoc, regularTranslation_comul, comp_actionHomLeft_assoc]
  have h := actionAssocIso_hom_naturality (regularTranslation k g) (regularTranslation k g) (𝟙 X)
  rw [actionHom_id, actionHom_def', actionHom_id] at h
  rw [h]

theorem repEnrichedCompHom_translation (g : G) {X Y Z : D} (a : regular k G ⊙ₗ X ⟶ Y)
    (b : regular k G ⊙ₗ Y ⟶ Z) :
    repEnrichedCompHom (regularTranslation k g ⊵ₗ X ≫ a) (regularTranslation k g ⊵ₗ Y ≫ b) =
      regularTranslation k g ⊵ₗ X ≫ repEnrichedCompHom a b := by
  simp only [repEnrichedCompHom, actionHomRight_comp, Category.assoc]
  rw [action_exchange_assoc, regularTranslation_actionHomLeft_comul_assoc]

theorem repEnrichedIdHom_translation (g : G) (X : D) :
    regularTranslation k g ⊵ₗ X ≫ repEnrichedIdHom (k := k) (G := G) X = repEnrichedIdHom X := by
  rw [repEnrichedIdHom, ← comp_actionHomLeft_assoc, regularTranslation_counit]

theorem repEnrichedIdHom_comp {X Y : D} (b : regular k G ⊙ₗ X ⟶ Y) :
    repEnrichedCompHom (repEnrichedIdHom X) b = b := by
  simp only [repEnrichedCompHom, repEnrichedIdHom, actionHomRight_comp, Category.assoc]
  have h := whiskerLeft_actionHomLeft (regular k G) (regularCounit k G) X
  rw [← cancel_mono (αₗ (regular k G) (𝟙_ _) X).hom] at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  rw [← reassoc_of% h, ← comp_actionHomLeft_assoc, regularComul_counit_right,
    ← rightUnitor_actionHom_assoc, ← comp_actionHomLeft_assoc, Iso.inv_hom_id, id_actionHomLeft,
    Category.id_comp]

theorem repEnrichedCompHom_id {X Y : D} (a : regular k G ⊙ₗ X ⟶ Y) :
    repEnrichedCompHom a (repEnrichedIdHom Y) = a := by
  simp only [repEnrichedCompHom, repEnrichedIdHom]
  rw [action_exchange_assoc, ← actionUnitIso_hom_naturality]
  have h := whiskerRight_actionHomLeft (regular k G) (regularCounit k G) X
  rw [← cancel_mono (αₗ (𝟙_ _) (regular k G) X).hom] at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  rw [← reassoc_of% h, ← comp_actionHomLeft_assoc, regularComul_counit_left,
    ← leftUnitor_actionHom_assoc, ← comp_actionHomLeft_assoc, Iso.inv_hom_id, id_actionHomLeft,
    Category.id_comp]

theorem repEnrichedCompHom_assoc {W X Y Z : D} (a : regular k G ⊙ₗ W ⟶ X)
    (b : regular k G ⊙ₗ X ⟶ Y) (c : regular k G ⊙ₗ Y ⟶ Z) :
    repEnrichedCompHom (repEnrichedCompHom a b) c =
      repEnrichedCompHom a (repEnrichedCompHom b c) := by
  simp only [repEnrichedCompHom, actionHomRight_comp, Category.assoc]
  rw [action_exchange_assoc]
  have h1 := whiskerLeft_actionHomLeft (regular k G) (regularComul k G) W
  rw [← cancel_mono (αₗ (regular k G) (regular k G ⊗ regular k G) W).hom] at h1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h1
  have h2 := whiskerRight_actionHomLeft (regular k G) (regularComul k G) W
  rw [← cancel_mono (αₗ (regular k G ⊗ regular k G) (regular k G) W).hom] at h2
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
  have h3 := tensor_actionHomRight (regular k G) (regular k G) a
  rw [← cancel_mono (αₗ (regular k G) (regular k G) X).hom] at h3
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h3
  rw [← reassoc_of% h1, ← reassoc_of% h2, reassoc_of% h3, ← comp_actionHomLeft_assoc,
    ← comp_actionHomLeft_assoc, ← regularComul_coassoc, comp_actionHomLeft_assoc,
    comp_actionHomLeft_assoc, associator_actionHom_assoc]
  simp only [comp_actionHomLeft, Category.assoc]

variable [Preadditive D] [Linear k D]

variable (k G D) in
/-- The action of `G` on `Hom_D(k[G] ⊗ X, Y)`: `g` sends `f` to the composite of the action of
the right translation `x ↦ x g` on `X` with `f`. -/
def repEnrichedHomRepresentation (X Y : D) : Representation k G (regular k G ⊙ₗ X ⟶ Y) where
  toFun g :=
    { toFun := fun f => regularTranslation k g ⊵ₗ X ≫ f
      map_add' := fun f f' => Preadditive.comp_add _ _ _ _ f f'
      map_smul' := fun c f => Linear.comp_smul _ _ _ _ c f }
  map_one' := by
    ext f
    simp [regularTranslation_one]
  map_mul' g h := by
    ext f
    simp [regularTranslation_mul]

variable [∀ V : Rep.FinDim k G, (actionLeft D V).Additive]
  [∀ V : Rep.FinDim k G, (actionLeft D V).Linear k]

variable (k G D) in
/-- The composition law `repEnrichedCompHom` as a `k`-bilinear map. -/
def repEnrichedCompBilinear (X Y Z : D) :
    (regular k G ⊙ₗ X ⟶ Y) →ₗ[k] (regular k G ⊙ₗ Y ⟶ Z) →ₗ[k] (regular k G ⊙ₗ X ⟶ Z) :=
  LinearMap.mk₂ k repEnrichedCompHom
    (fun a a' b => by
      have h : regular k G ⊴ₗ (a + a') = regular k G ⊴ₗ a + regular k G ⊴ₗ a' :=
        (actionLeft D (regular k G)).map_add
      simp only [repEnrichedCompHom, h, Preadditive.add_comp, Preadditive.comp_add])
    (fun c a b => by
      have h : regular k G ⊴ₗ (c • a) = c • regular k G ⊴ₗ a :=
        (actionLeft D (regular k G)).map_smul c a
      simp only [repEnrichedCompHom, h, Linear.smul_comp, Linear.comp_smul])
    (fun a b b' => by
      simp only [repEnrichedCompHom, Preadditive.comp_add])
    (fun c a b => by
      simp only [repEnrichedCompHom, Linear.comp_smul])

variable (k G D) in
/-- The `Repr(G)`-enriched category `D̄` of a `k`-linear category `D` with an action of
`Rep(G)`, for a finite group `G`: the category enriched over `Repr(G) = Rep k G` whose objects
are those of `D` and whose hom-object from `X` to `Y` is the representation of `G` on
`Hom_D(k[G] ⊗ X, Y)` in which `g` acts by composition with the action of the right translation
`x ↦ x g` of `k[G]`. The identity of `X` is `k[G] ⊗ X ⟶ 𝟙 ⊗ X ≅ X`, through the counit `g ↦ 1`,
and the composite of `a : k[G] ⊗ X ⟶ Y` and `b : k[G] ⊗ Y ⟶ Z` is
`k[G] ⊗ X ⟶ (k[G] ⊗ k[G]) ⊗ X ≅ k[G] ⊗ (k[G] ⊗ X) ⟶ k[G] ⊗ Y ⟶ Z`, through the comultiplication
`g ↦ g ⊗ g`.

Convention: the source's `Hom(X, Y)`, which represents `V ↦ Hom_D(V ⊗ X, Y)`, is taken in the model `Hom_D(R ⊗ X, Y)`, `R` the regular representation, with the structure that the representing isomorphisms induce; they exist when `|G|` is invertible in `k` and every `- ⊗ X` is `k`-linear; `k` is any field.

See more: dgno-braided-fusion-i p.36 -/
@[instance_reducible]
def repEnrichedCategory : EnrichedCategory (Rep.{u} k G) D where
  Hom X Y := Rep.of (repEnrichedHomRepresentation k G D X Y)
  id X := Rep.ofHom
    { toLinearMap := LinearMap.toSpanSingleton k _ (repEnrichedIdHom X)
      isIntertwining' := fun g => by
        ext
        simp [repEnrichedHomRepresentation, repEnrichedIdHom_translation] }
  comp X Y Z := Rep.ofHom
    { toLinearMap := TensorProduct.lift (repEnrichedCompBilinear k G D X Y Z)
      isIntertwining' := fun g => by
        refine TensorProduct.ext' fun a b => ?_
        exact repEnrichedCompHom_translation g a b }
  id_comp X Y := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun b => ?_))
    change repEnrichedCompHom ((1 : k) • repEnrichedIdHom X) b = b
    rw [one_smul, repEnrichedIdHom_comp]
  comp_id X Y := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => ?_))
    change repEnrichedCompHom a ((1 : k) • repEnrichedIdHom Y) = a
    rw [one_smul, repEnrichedCompHom_id]
  assoc W X Y Z := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (TensorProduct.ext_threefold' fun a b c => ?_))
    exact repEnrichedCompHom_assoc a b c

end CategoryTheory
