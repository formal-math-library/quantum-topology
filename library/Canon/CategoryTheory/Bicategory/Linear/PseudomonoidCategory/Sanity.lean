/-
Tests for the braided monoidal category made of an object of `LinCat^ss_k` by the cells of a
braided pseudomonoid, and for the balanced category of the image of a balanced pseudomonoid.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.CategoryTheory.Bicategory.Linear.DeligneStructure
import Canon.TensorCat.RibbonEquivalence
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Bordism.CircleCategory
import Canon.Lemmas.Bicategory.VectFiniteSemisimple
import Canon.Lemmas.DelignePseudomonoid.BraidedEquivalence
import Canon.Lemmas.DelignePseudomonoid.CategoryOfPseudomonoid
import Canon.Lemmas.DelignePseudomonoid.ScaledCell
import Canon.Lemmas.DelignePseudomonoid.SuperVectorModel
import Canon.Lemmas.DelignePseudomonoid.SemionModel
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.DelignePseudomonoid.ObjectNaturality

/-!
# Tests for the braided monoidal category of a pseudomonoid of linear categories

The tests hold for every Deligne symmetric monoidal structure `V` on the finite semisimple
linear categories; over `ℂ` they apply to every Deligne
structure, and one exists.

* Examples: every finite semisimple braided linear category is the braided category of some
  cells (`exists_cells_isBraidedEquivalenceOf`), and with a twist it is the balanced category of
  the image of a balanced pseudomonoid under the identity homomorphism
  (`exists_isBalancedCategoryOfImage`); so are vector spaces and super
  vector spaces with the parity (`vect_exists_isBalancedCategoryOfImage`,
  `sVec_exists_isBraidedEquivalenceOf`, `sVec_exists_isBalancedCategoryOfImage`).
* Conversely, the cells of every braided pseudomonoid make such a category of `A`, and every
  balanced pseudomonoid has such a balanced category (`exists_category_isBraidedEquivalenceOf`,
  `exists_balancedCategory_of_pseudomonoid`).
* Values: the cells give the unit the trivial self-braiding and the odd line of super vector
  spaces `-1` (`braidObj_unit_of_isBraidedEquivalenceOf`, `braidObj_odd`); the double braiding is
  the composite of two braidings (`app_doubleBraid_eq`), and the braiding isomorphism is linear
  in the 2-cell (`braidObj_scaleCell`, `braidObj_two_smul_odd`).
* Non-examples: a scalar other than `1` on the braiding cell, the associator cell or a unit
  cell destroys the relation (`not_isBraidedEquivalenceOf_scaled_braiding`,
  `not_isBraidedEquivalenceOf_scaled_associator`,
  `not_isBraidedEquivalenceOf_scaled_leftUnitor`,
  `not_isBraidedEquivalenceOf_scaled_rightUnitor`); representations of `ℤ/2` are not braided
  equivalent to super vector spaces (`not_isBraidedEquivalenceOf_repZ2`); super vector spaces
  with the identity as twist are not the balanced category of the image which has the parity
  (`not_isBalancedCategoryOfImage_refl`).
* The product of `A` is a functor of two variables (`mulHom_comp`, `mulHom_id`), and the
  associativity, unit and braiding isomorphisms given by the cells are natural
  (`assocObj_natural`, `leftUnitObj_natural`, `rightUnitObj_natural`, `braidObj_natural`).
* Invariance: if `E : C ≌ A` is a braided monoidal equivalence for the structure which the cells
  give to `A`, and `G : C' ⥤ C` is a `k`-linear braided monoidal functor, then every equivalence
  with functor `G ⋙ E` is one (`isBraidedEquivalenceOf_of_comp`), and so is every equivalence
  whose functor is isomorphic to that of `E` (`isBraidedEquivalenceOf_of_iso`).  So the balanced
  category of the image of a balanced pseudomonoid can be replaced by a braided equivalent
  category with the corresponding twist (`isBalancedCategoryOfImage_of_braided`).
* Bilinearity: the tensor product of a category with the relation is `k`-bilinear, because the
  Deligne product is (`bilinear_of_isBraidedEquivalenceOf`).
* Coherence: on the objects in the image of a braided monoidal equivalence `E : C ≌ A`, the
  isomorphisms given by the cells satisfy the pentagon, the triangle and the two hexagons
  (`pentagon_of_isBraidedEquivalenceOf`, `triangle_of_isBraidedEquivalenceOf`,
  `hexagon_of_isBraidedEquivalenceOf`, `hexagon'_of_isBraidedEquivalenceOf`): the equations of
  a braided monoidal category, which the relation does not ask of the cells, follow from it.
* Uniqueness: if `E` and an equivalence with functor `G ⋙ E` both are braided monoidal
  equivalences for this structure, then `G` has the structure of a braided monoidal functor
  (`nonempty_braided_of_comp`); hence two categories with the relation are braided monoidally
  equivalent (`nonempty_braided_trans_symm`).  If the equivalences carry twists `θ` and `θ'` to
  the same twist of `A`, then `G` carries `θ'` to `θ` (`map_twist_of_comp`).  So two balanced
  categories of the image of a balanced pseudomonoid are equivalent by a `k`-linear braided
  monoidal equivalence which preserves the twist
  (`exists_braided_equivalence_of_isBalancedCategoryOfImage`): the tensor product, the unit
  object, the associativity and unit isomorphisms, the braiding and the twist are all fixed by
  the cells.
* Balance: the twist of the balanced category of the image satisfies the two equations (18) of
  a balanced braided monoidal category, `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` and
  `θ_𝟙 = 𝟙` (`app_tensor_of_isBalancedCategoryOfImage`, `app_unit_of_isBalancedCategoryOfImage`),
  so it is the twist of a structure of `CategoryTheory.BalancedCategory`
  (`exists_balancedCategory_of_isBalancedCategoryOfImage`).  The multiplication by a scalar
  other than `1` is never such a twist (`not_isBalancedCategoryOfImage_smulAut`): the
  finite-dimensional rational vector spaces with the multiplication by `-1` are not the
  balanced category of the image of any balanced pseudomonoid
  (`not_isBalancedCategoryOfImage_fgModuleCat`).
* The semion category with the twist `i` is the balanced category of the image of a balanced
  pseudomonoid, and with the twist `-i` it is not the one of that pseudomonoid: the twist of
  order four shows the direction of the twist (`semion_exists_isBalancedCategoryOfImage`,
  `not_isBalancedCategoryOfImage_semionConjTwist`).
* These examples are not vacuous: over `ℂ` one Deligne structure carries all of them
  (`complex_exists_isBraidedEquivalenceOf`, `complex_exists_isBalancedCategoryOfImage`).
* Field theories: for the circle pseudomonoid of the bordism bicategory the relation gives the
  braided category of the circle (`isBraidedCircleCategory_of_circle`).
-/

namespace CategoryTheory.FinSemisimpleLinCat.PseudomonoidCategorySanity

universe w v u w₁ v₁ u₁

open CategoryTheory MonoidalCategory DeligneSymMonBicat
open _root_.CategoryTheory.Bicategory
open _root_.CategoryTheory.Functor
open scoped CategoryTheory.Prod

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k)
  {A : FinSemisimpleLinCat.{w, v, u} k}
  (m : V.monoidal.tensorObj A A ⟶ A) (e : V.monoidal.tensorUnit.unit ⟶ A)

variable {m e}
  {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
  {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
  {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
  {c : m ≅ V.symmetric.braiding.bApp A A ≫ m}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] {E : C ≌ A}
  {C' : Type u} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C']

/-- Invariance: if `E : C ≌ A` is a braided monoidal equivalence for the structure which the
cells give to `A`, and `G : C' ⥤ C` is a `k`-linear braided monoidal functor, then every
equivalence `E'` with functor `G ⋙ E` is a braided monoidal equivalence for this structure. -/
theorem isBraidedEquivalenceOf_of_comp (G : C' ⥤ C) [G.Braided] [G.Additive] [G.Linear k]
    {E' : C' ≌ A} (hE' : E'.functor = G ⋙ E.functor)
    (h : V.IsBraidedEquivalenceOf m e α l r c E) : V.IsBraidedEquivalenceOf m e α l r c E' := by
  obtain ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := h
  obtain ⟨F', inv, un, cu, tri⟩ := E'
  dsimp only at hE'
  subst hE'
  have hnatR : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      (τ X Y).hom ≫ V.mulHom m (𝟙 (E.functor.obj X)) (E.functor.map g) =
        E.functor.map (X ◁ g) ≫ (τ X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← hnat, id_tensorHom]
  have hnatL : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      (τ X Y).hom ≫ V.mulHom m (E.functor.map f) (𝟙 (E.functor.obj Y)) =
        E.functor.map (f ▷ Y) ≫ (τ X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← hnat, tensorHom_id]
  refine ⟨inferInstanceAs (G ⋙ E.functor).Additive,
    inferInstanceAs ((G ⋙ E.functor).Linear k),
    fun X Y => E.functor.mapIso (Monoidal.μIso G X Y).symm ≪≫ τ _ _,
    E.functor.mapIso (Monoidal.εIso G).symm ≪≫ ε, ?_, ?_, ?_, ?_, ?_⟩
  · intro X X' Y Y' f g
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Monoidal.μIso_inv, Category.assoc]
    rw [← hnat, ← E.functor.map_comp_assoc, ← E.functor.map_comp_assoc,
      OplaxMonoidal.δ_natural]
  · intro X Y W
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Monoidal.μIso_inv, Category.assoc, mulHom_id_comp, mulHom_comp_id]
    have key := congrArg E.functor.map (OplaxMonoidal.associativity G X Y W)
    simp only [Functor.map_comp] at key
    rw [reassoc_of% hnatR, reassoc_of% hnatL, ← hassoc, reassoc_of% key]
  · intro X
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Monoidal.μIso_inv, Monoidal.εIso_inv, Category.assoc, mulHom_comp_id]
    rw [reassoc_of% hnatL, ← hleft, ← E.functor.map_comp,
      ← E.functor.map_comp, OplaxMonoidal.left_unitality_hom]
  · intro X
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom, Monoidal.μIso_inv, Monoidal.εIso_inv, Category.assoc, mulHom_id_comp]
    rw [reassoc_of% hnatR, ← hright, ← E.functor.map_comp,
      ← E.functor.map_comp, OplaxMonoidal.right_unitality_hom]
  · intro X Y
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom,
      Functor.mapIso_hom, Iso.symm_hom, Monoidal.μIso_inv, Category.assoc]
    rw [← hbraid, ← E.functor.map_comp_assoc, ← E.functor.map_comp_assoc]
    congr 2
    rw [← cancel_epi (LaxMonoidal.μ G X Y), ← Category.assoc, Functor.LaxBraided.braided,
      Category.assoc, Monoidal.μ_δ, Category.comp_id, Monoidal.μ_δ_assoc]

/-- Invariance under isomorphism: if `E : C ≌ A` is a braided monoidal equivalence for the
structure which the cells give to `A`, then so is every equivalence whose functor is isomorphic
to the functor of `E`. -/
theorem isBraidedEquivalenceOf_of_iso {E' : C ≌ A} (φ : E.functor ≅ E'.functor)
    (h : V.IsBraidedEquivalenceOf m e α l r c E) : V.IsBraidedEquivalenceOf m e α l r c E' := by
  obtain ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := h
  refine ⟨Functor.additive_of_iso φ, Functor.linear_of_iso k φ,
    fun X Y => (φ.app (X ⊗ Y)).symm ≪≫ τ X Y ≪≫ mulIso V m (φ.app X) (φ.app Y),
    (φ.app (𝟙_ C)).symm ≪≫ ε, ?_, ?_, ?_, ?_, ?_⟩
  · intro X X' Y Y' f g
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, mulIso_hom, Category.assoc]
    rw [← mulHom_comp, ← φ.hom.naturality, ← φ.hom.naturality, mulHom_comp, ← reassoc_of% hnat,
      φ.inv.naturality_assoc]
  · intro X Y W
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, mulIso_hom, Category.assoc]
    rw [← mulHom_comp, mulHom_comp']
    simp only [Category.comp_id, Iso.hom_inv_id_app_assoc]
    rw [mulHom_split_right, mulHom_split_left, Category.assoc, assocObj_natural,
      ← reassoc_of% hassoc, φ.inv.naturality_assoc]
  · intro X
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, mulIso_hom, Category.assoc]
    rw [mulHom_comp']
    simp only [Category.comp_id, Iso.hom_inv_id_app_assoc]
    rw [mulHom_eq_left_right, Category.assoc, leftUnitObj_natural, ← reassoc_of% hleft,
      ← φ.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id]
  · intro X
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, mulIso_hom, Category.assoc]
    rw [mulHom_comp']
    simp only [Category.comp_id, Iso.hom_inv_id_app_assoc]
    rw [mulHom_eq_right_left, Category.assoc, rightUnitObj_natural, ← reassoc_of% hright,
      ← φ.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id]
  · intro X Y
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, mulIso_hom, Category.assoc]
    rw [braidObj_natural, ← reassoc_of% hbraid, φ.inv.naturality_assoc]

/-- The tensor product of a category which is braided monoidally equivalent to `A`, with the
structure which the cells give to `A`, is `k`-bilinear, as the Deligne product is. -/
theorem bilinear_of_isBraidedEquivalenceOf (h : V.IsBraidedEquivalenceOf m e α l r c E) :
    ∃ _ : MonoidalPreadditive C, MonoidalLinear k C := by
  obtain ⟨_, _, τ, -, hnat, -⟩ := h
  have key {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') : E.functor.map (f ⊗ₘ g) =
      (τ X Y).hom ≫ V.mulHom m (E.functor.map f) (E.functor.map g) ≫ (τ X' Y').inv := by
    rw [← reassoc_of% hnat f g, Iso.hom_inv_id, Category.comp_id]
  have hmul (x y x' y' : A) : ∃ b : TensorProduct k (x ⟶ x') (y ⟶ y') →ₗ[k]
      (V.mulObj m x y ⟶ V.mulObj m x' y'), ∀ f g, V.mulHom m f g = b (f ⊗ₜ g) := by
    obtain ⟨b, hb⟩ := (V.box.isDeligneProduct A A).exists_homEquiv x x' y y'
    exact ⟨m.functor.mapLinearMap k ∘ₗ b.toLinearMap, fun f g =>
      (congrArg m.functor.map (hb f g)).symm⟩
  choose b hb using hmul
  have hadd : MonoidalPreadditive C := by
    refine ⟨?_, ?_, fun f g => ?_, fun f g => ?_⟩ <;> refine E.functor.map_injective ?_ <;>
      simp [← id_tensorHom, ← tensorHom_id, key, hb, TensorProduct.tmul_add, TensorProduct.add_tmul]
  refine ⟨hadd, fun X _ _ a f => ?_, fun a _ _ f X => ?_⟩ <;> refine E.functor.map_injective ?_ <;>
    simp [← id_tensorHom, ← tensorHom_id, key, hb, ← TensorProduct.smul_tmul']

/-- Coherence, the pentagon: on the objects in the image of a braided monoidal equivalence
`E : C ≌ A` for the structure which the cells give to `A`, the associativity isomorphisms made
of the 2-cell `α` satisfy Mac Lane's pentagon, because `E` carries the associator of `C` to
them. -/
theorem pentagon_of_isBraidedEquivalenceOf (h : V.IsBraidedEquivalenceOf m e α l r c E)
    (X Y W T : C) :
    V.mulHom m (V.assocObj m α (E.functor.obj X) (E.functor.obj Y) (E.functor.obj W)).hom
          (𝟙 (E.functor.obj T)) ≫
        (V.assocObj m α (E.functor.obj X) (V.mulObj m (E.functor.obj Y) (E.functor.obj W))
          (E.functor.obj T)).hom ≫
        V.mulHom m (𝟙 (E.functor.obj X))
          (V.assocObj m α (E.functor.obj Y) (E.functor.obj W) (E.functor.obj T)).hom =
      (V.assocObj m α (V.mulObj m (E.functor.obj X) (E.functor.obj Y)) (E.functor.obj W)
          (E.functor.obj T)).hom ≫
        (V.assocObj m α (E.functor.obj X) (E.functor.obj Y)
          (V.mulObj m (E.functor.obj W) (E.functor.obj T))).hom := by
  obtain ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := h
  have hnatR : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      (τ X Y).hom ≫ V.mulHom m (𝟙 (E.functor.obj X)) (E.functor.map g) =
        E.functor.map (X ◁ g) ≫ (τ X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← hnat, id_tensorHom]
  have hnatL : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      (τ X Y).hom ≫ V.mulHom m (E.functor.map f) (𝟙 (E.functor.obj Y)) =
        E.functor.map (f ▷ Y) ≫ (τ X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← hnat, tensorHom_id]
  let x := E.functor.obj X
  let y := E.functor.obj Y
  let w' := E.functor.obj W
  let t := E.functor.obj T
  have A : V.mulHom m (τ (X ⊗ Y) W).hom (𝟙 t) ≫
      V.mulHom m (V.mulHom m (τ X Y).hom (𝟙 w')) (𝟙 t) ≫
      V.mulHom m (V.assocObj m α x y w').hom (𝟙 t) =
      V.mulHom m (E.functor.map (α_ X Y W).hom) (𝟙 t) ≫
        V.mulHom m (τ X (Y ⊗ W)).hom (𝟙 t) ≫
        V.mulHom m (V.mulHom m (𝟙 x) (τ Y W).hom) (𝟙 t) := by
    rw [← mulHom_comp_id, ← mulHom_comp_id, ← mulHom_comp_id, ← mulHom_comp_id, hassoc]
  have Cn : V.mulHom m (V.mulHom m (𝟙 x) (τ Y W).hom) (𝟙 t) ≫
      (V.assocObj m α x (V.mulObj m y w') t).hom =
      (V.assocObj m α x (E.functor.obj (Y ⊗ W)) t).hom ≫
        V.mulHom m (𝟙 x) (V.mulHom m (τ Y W).hom (𝟙 t)) :=
    assocObj_natural V m α (𝟙 x) (τ Y W).hom (𝟙 t)
  have Ee : V.mulHom m (𝟙 x) (τ (Y ⊗ W) T).hom ≫
      V.mulHom m (𝟙 x) (V.mulHom m (τ Y W).hom (𝟙 t)) ≫
      V.mulHom m (𝟙 x) (V.assocObj m α y w' t).hom =
      V.mulHom m (𝟙 x) (E.functor.map (α_ Y W T).hom) ≫
        V.mulHom m (𝟙 x) (τ Y (W ⊗ T)).hom ≫
        V.mulHom m (𝟙 x) (V.mulHom m (𝟙 y) (τ W T).hom) := by
    rw [← mulHom_id_comp, ← mulHom_id_comp, ← mulHom_id_comp, ← mulHom_id_comp, hassoc]
  have L : ((τ ((X ⊗ Y) ⊗ W) T).hom ≫ V.mulHom m (τ (X ⊗ Y) W).hom (𝟙 t) ≫
        V.mulHom m (V.mulHom m (τ X Y).hom (𝟙 w')) (𝟙 t)) ≫
      V.mulHom m (V.assocObj m α x y w').hom (𝟙 t) ≫
        (V.assocObj m α x (V.mulObj m y w') t).hom ≫
        V.mulHom m (𝟙 x) (V.assocObj m α y w' t).hom =
      E.functor.map ((α_ X Y W).hom ▷ T ≫ (α_ X (Y ⊗ W) T).hom ≫ X ◁ (α_ Y W T).hom) ≫
        (τ X (Y ⊗ (W ⊗ T))).hom ≫ V.mulHom m (𝟙 x) (τ Y (W ⊗ T)).hom ≫
        V.mulHom m (𝟙 x) (V.mulHom m (𝟙 y) (τ W T).hom) := by
    simp only [Category.assoc, Functor.map_comp]
    rw [reassoc_of% A, reassoc_of% hnatL, reassoc_of% Cn, ← reassoc_of% (hassoc X (Y ⊗ W) T),
      Ee, reassoc_of% hnatR]
  have G : V.mulHom m (V.mulHom m (τ X Y).hom (𝟙 w')) (𝟙 t) ≫
      (V.assocObj m α (V.mulObj m x y) w' t).hom =
      (V.assocObj m α (E.functor.obj (X ⊗ Y)) w' t).hom ≫
        V.mulHom m (τ X Y).hom (V.mulHom m (𝟙 w') (𝟙 t)) :=
    assocObj_natural V m α (τ X Y).hom (𝟙 w') (𝟙 t)
  have I : V.mulHom m (𝟙 (E.functor.obj (X ⊗ Y))) (τ W T).hom ≫
      V.mulHom m (τ X Y).hom (V.mulHom m (𝟙 w') (𝟙 t)) =
      V.mulHom m (τ X Y).hom (𝟙 (E.functor.obj (W ⊗ T))) ≫
        V.mulHom m (V.mulHom m (𝟙 x) (𝟙 y)) (τ W T).hom := by
    rw [← mulHom_comp, ← mulHom_comp, mulHom_id, mulHom_id, Category.id_comp, Category.comp_id,
      Category.comp_id, Category.id_comp]
  have J : V.mulHom m (V.mulHom m (𝟙 x) (𝟙 y)) (τ W T).hom ≫
      (V.assocObj m α x y (V.mulObj m w' t)).hom =
      (V.assocObj m α x y (E.functor.obj (W ⊗ T))).hom ≫
        V.mulHom m (𝟙 x) (V.mulHom m (𝟙 y) (τ W T).hom) :=
    assocObj_natural V m α (𝟙 x) (𝟙 y) (τ W T).hom
  have R : ((τ ((X ⊗ Y) ⊗ W) T).hom ≫ V.mulHom m (τ (X ⊗ Y) W).hom (𝟙 t) ≫
        V.mulHom m (V.mulHom m (τ X Y).hom (𝟙 w')) (𝟙 t)) ≫
      (V.assocObj m α (V.mulObj m x y) w' t).hom ≫
        (V.assocObj m α x y (V.mulObj m w' t)).hom =
      E.functor.map ((α_ (X ⊗ Y) W T).hom ≫ (α_ X Y (W ⊗ T)).hom) ≫
        (τ X (Y ⊗ (W ⊗ T))).hom ≫ V.mulHom m (𝟙 x) (τ Y (W ⊗ T)).hom ≫
        V.mulHom m (𝟙 x) (V.mulHom m (𝟙 y) (τ W T).hom) := by
    simp only [Category.assoc, Functor.map_comp]
    rw [reassoc_of% G, ← reassoc_of% (hassoc (X ⊗ Y) W T), reassoc_of% I, J,
      ← reassoc_of% (hassoc X Y (W ⊗ T))]
  have hP : IsIso ((τ ((X ⊗ Y) ⊗ W) T).hom ≫ V.mulHom m (τ (X ⊗ Y) W).hom (𝟙 t) ≫
      V.mulHom m (V.mulHom m (τ X Y).hom (𝟙 w')) (𝟙 t)) := by
    have h1 : IsIso (V.mulHom m (τ (X ⊗ Y) W).hom (𝟙 t)) :=
      (mulIso V m (τ (X ⊗ Y) W) (Iso.refl _)).isIso_hom
    have h2 : IsIso (V.mulHom m (V.mulHom m (τ X Y).hom (𝟙 w')) (𝟙 t)) :=
      (mulIso V m (mulIso V m (τ X Y) (Iso.refl _)) (Iso.refl _)).isIso_hom
    infer_instance
  rw [← cancel_epi ((τ ((X ⊗ Y) ⊗ W) T).hom ≫ V.mulHom m (τ (X ⊗ Y) W).hom (𝟙 t) ≫
      V.mulHom m (V.mulHom m (τ X Y).hom (𝟙 w')) (𝟙 t))]
  exact L.trans ((congrArg (fun f => E.functor.map f ≫ _)
    (MonoidalCategory.pentagon X Y W T)).trans R.symm)

/-- Coherence, the triangle: on the objects in the image of a braided monoidal equivalence
`E : C ≌ A` for the structure which the cells give to `A`, the associativity isomorphism at the
unit object `e 1` and the two unit isomorphisms made of the 2-cells `α`, `l` and `r` satisfy the
triangle identity. -/
theorem triangle_of_isBraidedEquivalenceOf (h : V.IsBraidedEquivalenceOf m e α l r c E)
    (X Y : C) :
    (V.assocObj m α (E.functor.obj X) (e.functor.obj V.unitObj) (E.functor.obj Y)).hom ≫
        V.mulHom m (𝟙 (E.functor.obj X)) (V.leftUnitObj m e l (E.functor.obj Y)).hom =
      V.mulHom m (V.rightUnitObj m e r (E.functor.obj X)).hom (𝟙 (E.functor.obj Y)) := by
  obtain ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := h
  have hnatR : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      (τ X Y).hom ≫ V.mulHom m (𝟙 (E.functor.obj X)) (E.functor.map g) =
        E.functor.map (X ◁ g) ≫ (τ X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← hnat, id_tensorHom]
  have hnatL : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      (τ X Y).hom ≫ V.mulHom m (E.functor.map f) (𝟙 (E.functor.obj Y)) =
        E.functor.map (f ▷ Y) ≫ (τ X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← hnat, tensorHom_id]
  let x := E.functor.obj X
  let y := E.functor.obj Y
  have N : V.mulHom m (V.mulHom m (𝟙 x) ε.hom) (𝟙 y) ≫
      (V.assocObj m α x (e.functor.obj V.unitObj) y).hom =
      (V.assocObj m α x (E.functor.obj (𝟙_ C)) y).hom ≫
        V.mulHom m (𝟙 x) (V.mulHom m ε.hom (𝟙 y)) :=
    assocObj_natural V m α (𝟙 x) ε.hom (𝟙 y)
  have Ll : V.mulHom m (𝟙 x) (τ (𝟙_ C) Y).hom ≫ V.mulHom m (𝟙 x) (V.mulHom m ε.hom (𝟙 y)) ≫
      V.mulHom m (𝟙 x) (V.leftUnitObj m e l y).hom =
      V.mulHom m (𝟙 x) (E.functor.map (λ_ Y).hom) := by
    rw [← mulHom_id_comp, ← mulHom_id_comp, hleft]
  have Rr : V.mulHom m (τ X (𝟙_ C)).hom (𝟙 y) ≫ V.mulHom m (V.mulHom m (𝟙 x) ε.hom) (𝟙 y) ≫
      V.mulHom m (V.rightUnitObj m e r x).hom (𝟙 y) =
      V.mulHom m (E.functor.map (ρ_ X).hom) (𝟙 y) := by
    rw [← mulHom_comp_id, ← mulHom_comp_id, hright]
  have L : ((τ (X ⊗ 𝟙_ C) Y).hom ≫ V.mulHom m (τ X (𝟙_ C)).hom (𝟙 y) ≫
        V.mulHom m (V.mulHom m (𝟙 x) ε.hom) (𝟙 y)) ≫
      (V.assocObj m α x (e.functor.obj V.unitObj) y).hom ≫
        V.mulHom m (𝟙 x) (V.leftUnitObj m e l y).hom =
      E.functor.map ((α_ X (𝟙_ C) Y).hom ≫ X ◁ (λ_ Y).hom) ≫ (τ X Y).hom := by
    simp only [Category.assoc, Functor.map_comp]
    rw [reassoc_of% N, ← reassoc_of% (hassoc X (𝟙_ C) Y), Ll, hnatR]
  have R : ((τ (X ⊗ 𝟙_ C) Y).hom ≫ V.mulHom m (τ X (𝟙_ C)).hom (𝟙 y) ≫
        V.mulHom m (V.mulHom m (𝟙 x) ε.hom) (𝟙 y)) ≫
      V.mulHom m (V.rightUnitObj m e r x).hom (𝟙 y) =
      E.functor.map ((ρ_ X).hom ▷ Y) ≫ (τ X Y).hom := by
    simp only [Category.assoc]
    rw [Rr, hnatL]
  have hP : IsIso ((τ (X ⊗ 𝟙_ C) Y).hom ≫ V.mulHom m (τ X (𝟙_ C)).hom (𝟙 y) ≫
      V.mulHom m (V.mulHom m (𝟙 x) ε.hom) (𝟙 y)) := by
    have h1 : IsIso (V.mulHom m (τ X (𝟙_ C)).hom (𝟙 y)) :=
      (mulIso V m (τ X (𝟙_ C)) (Iso.refl _)).isIso_hom
    have h2 : IsIso (V.mulHom m (V.mulHom m (𝟙 x) ε.hom) (𝟙 y)) :=
      (mulIso V m (mulIso V m (Iso.refl _) ε) (Iso.refl _)).isIso_hom
    infer_instance
  rw [← cancel_epi ((τ (X ⊗ 𝟙_ C) Y).hom ≫ V.mulHom m (τ X (𝟙_ C)).hom (𝟙 y) ≫
      V.mulHom m (V.mulHom m (𝟙 x) ε.hom) (𝟙 y))]
  exact L.trans ((congrArg (fun f => E.functor.map f ≫ _)
    (MonoidalCategory.triangle X Y)).trans R.symm)

/-- Coherence, the first hexagon: on the objects in the image of a braided monoidal equivalence
`E : C ≌ A` for the structure which the cells give to `A`, the braiding isomorphisms made of the
2-cell `c` and the associativity isomorphisms made of `α` satisfy the hexagon identity for the
braiding of `x` with `y ⊗ w`. -/
theorem hexagon_of_isBraidedEquivalenceOf (h : V.IsBraidedEquivalenceOf m e α l r c E)
    (X Y W : C) :
    (V.assocObj m α (E.functor.obj X) (E.functor.obj Y) (E.functor.obj W)).hom ≫
        (V.braidObj m c (E.functor.obj X)
          (V.mulObj m (E.functor.obj Y) (E.functor.obj W))).hom ≫
        (V.assocObj m α (E.functor.obj Y) (E.functor.obj W) (E.functor.obj X)).hom =
      V.mulHom m (V.braidObj m c (E.functor.obj X) (E.functor.obj Y)).hom
          (𝟙 (E.functor.obj W)) ≫
        (V.assocObj m α (E.functor.obj Y) (E.functor.obj X) (E.functor.obj W)).hom ≫
        V.mulHom m (𝟙 (E.functor.obj Y))
          (V.braidObj m c (E.functor.obj X) (E.functor.obj W)).hom := by
  obtain ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := h
  have hnatR : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      (τ X Y).hom ≫ V.mulHom m (𝟙 (E.functor.obj X)) (E.functor.map g) =
        E.functor.map (X ◁ g) ≫ (τ X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← hnat, id_tensorHom]
  have hnatL : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      (τ X Y).hom ≫ V.mulHom m (E.functor.map f) (𝟙 (E.functor.obj Y)) =
        E.functor.map (f ▷ Y) ≫ (τ X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← hnat, tensorHom_id]
  let x := E.functor.obj X
  let y := E.functor.obj Y
  let w' := E.functor.obj W
  have N : V.mulHom m (𝟙 x) (τ Y W).hom ≫ (V.braidObj m c x (V.mulObj m y w')).hom =
      (V.braidObj m c x (E.functor.obj (Y ⊗ W))).hom ≫ V.mulHom m (τ Y W).hom (𝟙 x) :=
    braidObj_natural V m c (𝟙 x) (τ Y W).hom
  have B1 : V.mulHom m (τ X Y).hom (𝟙 w') ≫ V.mulHom m (V.braidObj m c x y).hom (𝟙 w') =
      V.mulHom m (E.functor.map (β_ X Y).hom) (𝟙 w') ≫ V.mulHom m (τ Y X).hom (𝟙 w') := by
    rw [← mulHom_comp_id, ← mulHom_comp_id, hbraid]
  have B2 : V.mulHom m (𝟙 y) (τ X W).hom ≫ V.mulHom m (𝟙 y) (V.braidObj m c x w').hom =
      V.mulHom m (𝟙 y) (E.functor.map (β_ X W).hom) ≫ V.mulHom m (𝟙 y) (τ W X).hom := by
    rw [← mulHom_id_comp, ← mulHom_id_comp, hbraid]
  have L : ((τ (X ⊗ Y) W).hom ≫ V.mulHom m (τ X Y).hom (𝟙 w')) ≫
      (V.assocObj m α x y w').hom ≫ (V.braidObj m c x (V.mulObj m y w')).hom ≫
        (V.assocObj m α y w' x).hom =
      E.functor.map ((α_ X Y W).hom ≫ (β_ X (Y ⊗ W)).hom ≫ (α_ Y W X).hom) ≫
        (τ Y (W ⊗ X)).hom ≫ V.mulHom m (𝟙 y) (τ W X).hom := by
    simp only [Category.assoc, Functor.map_comp]
    rw [← reassoc_of% (hassoc X Y W), reassoc_of% N, ← reassoc_of% (hbraid X (Y ⊗ W)),
      ← hassoc Y W X]
  have R : ((τ (X ⊗ Y) W).hom ≫ V.mulHom m (τ X Y).hom (𝟙 w')) ≫
      V.mulHom m (V.braidObj m c x y).hom (𝟙 w') ≫ (V.assocObj m α y x w').hom ≫
        V.mulHom m (𝟙 y) (V.braidObj m c x w').hom =
      E.functor.map ((β_ X Y).hom ▷ W ≫ (α_ Y X W).hom ≫ Y ◁ (β_ X W).hom) ≫
        (τ Y (W ⊗ X)).hom ≫ V.mulHom m (𝟙 y) (τ W X).hom := by
    simp only [Category.assoc, Functor.map_comp]
    rw [reassoc_of% B1, reassoc_of% hnatL, ← reassoc_of% (hassoc Y X W), B2,
      reassoc_of% hnatR]
  have hP : IsIso ((τ (X ⊗ Y) W).hom ≫ V.mulHom m (τ X Y).hom (𝟙 w')) := by
    have h1 : IsIso (V.mulHom m (τ X Y).hom (𝟙 w')) :=
      (mulIso V m (τ X Y) (Iso.refl _)).isIso_hom
    infer_instance
  rw [← cancel_epi ((τ (X ⊗ Y) W).hom ≫ V.mulHom m (τ X Y).hom (𝟙 w'))]
  exact L.trans ((congrArg (fun f => E.functor.map f ≫ _)
    (BraidedCategory.hexagon_forward X Y W)).trans R.symm)

/-- Coherence, the second hexagon: on the objects in the image of a braided monoidal
equivalence `E : C ≌ A` for the structure which the cells give to `A`, the braiding isomorphisms
made of the 2-cell `c` and the inverses of the associativity isomorphisms made of `α` satisfy
the hexagon identity for the braiding of `x ⊗ y` with `w`. -/
theorem hexagon'_of_isBraidedEquivalenceOf (h : V.IsBraidedEquivalenceOf m e α l r c E)
    (X Y W : C) :
    (V.assocObj m α (E.functor.obj X) (E.functor.obj Y) (E.functor.obj W)).inv ≫
        (V.braidObj m c (V.mulObj m (E.functor.obj X) (E.functor.obj Y))
          (E.functor.obj W)).hom ≫
        (V.assocObj m α (E.functor.obj W) (E.functor.obj X) (E.functor.obj Y)).inv =
      V.mulHom m (𝟙 (E.functor.obj X))
          (V.braidObj m c (E.functor.obj Y) (E.functor.obj W)).hom ≫
        (V.assocObj m α (E.functor.obj X) (E.functor.obj W) (E.functor.obj Y)).inv ≫
        V.mulHom m (V.braidObj m c (E.functor.obj X) (E.functor.obj W)).hom
          (𝟙 (E.functor.obj Y)) := by
  obtain ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := h
  have hnatR : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      (τ X Y).hom ≫ V.mulHom m (𝟙 (E.functor.obj X)) (E.functor.map g) =
        E.functor.map (X ◁ g) ≫ (τ X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← hnat, id_tensorHom]
  have hnatL : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      (τ X Y).hom ≫ V.mulHom m (E.functor.map f) (𝟙 (E.functor.obj Y)) =
        E.functor.map (f ▷ Y) ≫ (τ X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← hnat, tensorHom_id]
  have hassoc' : ∀ X Y W : C,
      E.functor.map (α_ X Y W).inv ≫ (τ (X ⊗ Y) W).hom ≫
          V.mulHom m (τ X Y).hom (𝟙 (E.functor.obj W)) =
        (τ X (Y ⊗ W)).hom ≫ V.mulHom m (𝟙 (E.functor.obj X)) (τ Y W).hom ≫
          (V.assocObj m α (E.functor.obj X) (E.functor.obj Y) (E.functor.obj W)).inv := by
    intro X Y W
    rw [← cancel_mono (V.assocObj m α (E.functor.obj X) (E.functor.obj Y)
      (E.functor.obj W)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hassoc, ← E.functor.map_comp_assoc, Iso.inv_hom_id, E.functor.map_id,
      Category.id_comp]
  let x := E.functor.obj X
  let y := E.functor.obj Y
  let w' := E.functor.obj W
  have N : V.mulHom m (τ X Y).hom (𝟙 w') ≫ (V.braidObj m c (V.mulObj m x y) w').hom =
      (V.braidObj m c (E.functor.obj (X ⊗ Y)) w').hom ≫ V.mulHom m (𝟙 w') (τ X Y).hom :=
    braidObj_natural V m c (τ X Y).hom (𝟙 w')
  have B1 : V.mulHom m (𝟙 x) (τ Y W).hom ≫ V.mulHom m (𝟙 x) (V.braidObj m c y w').hom =
      V.mulHom m (𝟙 x) (E.functor.map (β_ Y W).hom) ≫ V.mulHom m (𝟙 x) (τ W Y).hom := by
    rw [← mulHom_id_comp, ← mulHom_id_comp, hbraid]
  have B2 : V.mulHom m (τ X W).hom (𝟙 y) ≫ V.mulHom m (V.braidObj m c x w').hom (𝟙 y) =
      V.mulHom m (E.functor.map (β_ X W).hom) (𝟙 y) ≫ V.mulHom m (τ W X).hom (𝟙 y) := by
    rw [← mulHom_comp_id, ← mulHom_comp_id, hbraid]
  have L : ((τ X (Y ⊗ W)).hom ≫ V.mulHom m (𝟙 x) (τ Y W).hom) ≫
      (V.assocObj m α x y w').inv ≫ (V.braidObj m c (V.mulObj m x y) w').hom ≫
        (V.assocObj m α w' x y).inv =
      E.functor.map ((α_ X Y W).inv ≫ (β_ (X ⊗ Y) W).hom ≫ (α_ W X Y).inv) ≫
        (τ (W ⊗ X) Y).hom ≫ V.mulHom m (τ W X).hom (𝟙 y) := by
    simp only [Category.assoc, Functor.map_comp]
    rw [← reassoc_of% (hassoc' X Y W), reassoc_of% N, ← reassoc_of% (hbraid (X ⊗ Y) W),
      ← hassoc' W X Y]
  have R : ((τ X (Y ⊗ W)).hom ≫ V.mulHom m (𝟙 x) (τ Y W).hom) ≫
      V.mulHom m (𝟙 x) (V.braidObj m c y w').hom ≫ (V.assocObj m α x w' y).inv ≫
        V.mulHom m (V.braidObj m c x w').hom (𝟙 y) =
      E.functor.map (X ◁ (β_ Y W).hom ≫ (α_ X W Y).inv ≫ (β_ X W).hom ▷ Y) ≫
        (τ (W ⊗ X) Y).hom ≫ V.mulHom m (τ W X).hom (𝟙 y) := by
    simp only [Category.assoc, Functor.map_comp]
    rw [reassoc_of% B1, reassoc_of% hnatR, ← reassoc_of% (hassoc' X W Y), B2,
      reassoc_of% hnatL]
  have hP : IsIso ((τ X (Y ⊗ W)).hom ≫ V.mulHom m (𝟙 x) (τ Y W).hom) := by
    have h1 : IsIso (V.mulHom m (𝟙 x) (τ Y W).hom) :=
      (mulIso V m (Iso.refl _) (τ Y W)).isIso_hom
    infer_instance
  rw [← cancel_epi ((τ X (Y ⊗ W)).hom ≫ V.mulHom m (𝟙 x) (τ Y W).hom)]
  exact L.trans ((congrArg (fun f => E.functor.map f ≫ _)
    (BraidedCategory.hexagon_reverse X Y W)).trans R.symm)

/-- Uniqueness: if `E : C ≌ A` and an equivalence `E'` with functor `G ⋙ E` both are braided
monoidal equivalences for the structure which the cells give to `A`, then the functor
`G : C' ⥤ C` has the structure of a braided monoidal functor.  So the cells fix the tensor
product, the unit object, the associativity and unit isomorphisms and the braiding of `C`. -/
theorem nonempty_braided_of_comp (G : C' ⥤ C) {E' : C' ≌ A}
    (hE' : E'.functor = G ⋙ E.functor) (h : V.IsBraidedEquivalenceOf m e α l r c E)
    (h' : V.IsBraidedEquivalenceOf m e α l r c E') : Nonempty G.Braided := by
  obtain ⟨hadd, hlin, τ, ε, hnat, hassoc, hleft, hright, hbraid⟩ := h
  obtain ⟨F', inv, un, cu, tri⟩ := E'
  dsimp only at hE'
  subst hE'
  obtain ⟨-, -, τ', ε', hnat', hassoc', hleft', hright', hbraid'⟩ := h'
  dsimp only [Functor.comp_obj, Functor.comp_map] at τ' ε' hnat' hassoc' hleft' hright' hbraid'
  have hnatR : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      (τ X Y).hom ≫ V.mulHom m (𝟙 (E.functor.obj X)) (E.functor.map g) =
        E.functor.map (X ◁ g) ≫ (τ X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← hnat, id_tensorHom]
  have hnatL : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      (τ X Y).hom ≫ V.mulHom m (E.functor.map f) (𝟙 (E.functor.obj Y)) =
        E.functor.map (f ▷ Y) ≫ (τ X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← hnat, tensorHom_id]
  have hnatR' : ∀ (X : C') {Y Y' : C'} (g : Y ⟶ Y'),
      (τ' X Y).hom ≫ V.mulHom m (𝟙 (E.functor.obj (G.obj X))) (E.functor.map (G.map g)) =
        E.functor.map (G.map (X ◁ g)) ≫ (τ' X Y').hom := fun X Y Y' g => by
    rw [← E.functor.map_id, ← G.map_id, ← hnat', id_tensorHom]
  have hnatL' : ∀ {X X' : C'} (f : X ⟶ X') (Y : C'),
      (τ' X Y).hom ≫ V.mulHom m (E.functor.map (G.map f)) (𝟙 (E.functor.obj (G.obj Y))) =
        E.functor.map (G.map (f ▷ Y)) ≫ (τ' X' Y).hom := fun f Y => by
    rw [← E.functor.map_id, ← G.map_id, ← hnat', tensorHom_id]
  let δ : ∀ X Y : C', G.obj (X ⊗ Y) ≅ G.obj X ⊗ G.obj Y := fun X Y =>
    E.functor.preimageIso (τ' X Y ≪≫ (τ (G.obj X) (G.obj Y)).symm)
  let η : G.obj (𝟙_ C') ≅ 𝟙_ C := E.functor.preimageIso (ε' ≪≫ ε.symm)
  have hδ : ∀ X Y : C', E.functor.map (δ X Y).hom = (τ' X Y).hom ≫ (τ _ _).inv := fun X Y => by
    simp [δ]
  have hη : E.functor.map η.hom = ε'.hom ≫ ε.inv := by simp [η]
  have natL : ∀ {X Y : C'} (f : X ⟶ Y) (X' : C'),
      (δ X X').hom ≫ G.map f ▷ G.obj X' = G.map (f ▷ X') ≫ (δ Y X').hom := fun {X Y} f X' => by
    apply E.functor.map_injective
    rw [← cancel_mono (τ _ _).hom]
    simp only [Functor.map_comp, hδ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hnatL, Iso.inv_hom_id_assoc, hnatL']
  have natR : ∀ {X Y : C'} (X' : C') (f : X ⟶ Y),
      (δ X' X).hom ≫ G.obj X' ◁ G.map f = G.map (X' ◁ f) ≫ (δ X' Y).hom := fun {X Y} X' f => by
    apply E.functor.map_injective
    rw [← cancel_mono (τ _ _).hom]
    simp only [Functor.map_comp, hδ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hnatR, Iso.inv_hom_id_assoc, hnatR']
  have assoc : ∀ X Y Z : C', (δ (X ⊗ Y) Z).hom ≫ (δ X Y).hom ▷ G.obj Z ≫
      (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom =
        G.map (α_ X Y Z).hom ≫ (δ X (Y ⊗ Z)).hom ≫ G.obj X ◁ (δ Y Z).hom := fun X Y Z => by
    apply E.functor.map_injective
    rw [← cancel_mono (τ _ _).hom, ← cancel_mono (mulIso V m (Iso.refl _) (τ _ _)).hom]
    simp only [Functor.map_comp, hδ, Category.assoc, mulIso_hom, Iso.refl_hom]
    rw [hassoc, ← reassoc_of% hnatL, Iso.inv_hom_id_assoc, hδ, ← reassoc_of% hnatR,
      Iso.inv_hom_id_assoc, hδ, ← mulHom_comp_id_assoc, ← mulHom_id_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hassoc']
  have left : ∀ X : C', (λ_ (G.obj X)).inv =
      G.map (λ_ X).inv ≫ (δ (𝟙_ C') X).hom ≫ η.hom ▷ G.obj X := fun X => by
    rw [← Functor.mapIso_inv, Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc]
    apply E.functor.map_injective
    simp only [Functor.map_comp, hδ, Category.assoc, Functor.mapIso_hom]
    rw [hleft, ← reassoc_of% hnatL, Iso.inv_hom_id_assoc, hη, ← mulHom_comp_id_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hleft']
  have right : ∀ X : C', (ρ_ (G.obj X)).inv =
      G.map (ρ_ X).inv ≫ (δ X (𝟙_ C')).hom ≫ G.obj X ◁ η.hom := fun X => by
    rw [← Functor.mapIso_inv, Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc]
    apply E.functor.map_injective
    simp only [Functor.map_comp, hδ, Category.assoc, Functor.mapIso_hom]
    rw [hright, ← reassoc_of% hnatR, Iso.inv_hom_id_assoc, hη, ← mulHom_id_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hright']
  have braid : ∀ X Y : C', G.map (β_ X Y).hom ≫ (δ Y X).hom =
      (δ X Y).hom ≫ (β_ (G.obj X) (G.obj Y)).hom := fun X Y => by
    apply E.functor.map_injective
    rw [← cancel_mono (τ _ _).hom]
    simp only [Functor.map_comp, hδ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hbraid, Iso.inv_hom_id_assoc, hbraid']
  let core : G.CoreMonoidal := CoreMonoidal.mk' η.symm (fun X Y => (δ X Y).symm) natL natR
    assoc left right
  exact ⟨{ core.toMonoidal with
    braided := fun X Y => by
      change (δ X Y).inv ≫ G.map (β_ X Y).hom = (β_ (G.obj X) (G.obj Y)).hom ≫ (δ Y X).inv
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, braid] }⟩

/-- The isomorphism from the functor of `E'` to the functor of `(E'.trans E.symm).trans E`. -/
def transSymmTransIso (E : C ≌ A) (E' : C' ≌ A) :
    E'.functor ≅ ((E'.trans E.symm).trans E).functor :=
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft E'.functor E.counitIso.symm ≪≫
    (Functor.associator _ _ _).symm

/-- Uniqueness: two braided monoidal `k`-linear categories which are equivalent, by braided
monoidal equivalences `E` and `E'`, to the category `A` with the structure given by the cells
are braided monoidally equivalent: the equivalence `E'` followed by the inverse of `E` has the
structure of a braided monoidal functor. -/
theorem nonempty_braided_trans_symm {E' : C' ≌ A}
    (h : V.IsBraidedEquivalenceOf m e α l r c E) (h' : V.IsBraidedEquivalenceOf m e α l r c E') :
    Nonempty (E'.trans E.symm).functor.Braided :=
  nonempty_braided_of_comp V (E'.trans E.symm).functor (E' := (E'.trans E.symm).trans E) rfl h
    (isBraidedEquivalenceOf_of_iso V (transSymmTransIso E E') h')

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C']
  [Linear k C'] [MonoidalCategory C'] [BraidedCategory C'] in
/-- Uniqueness of the twist: if `E : C ≌ A` carries a twist `θ` of `C` to the components of a
2-cell `t` on the identity of `A`, and an equivalence `E'` with functor `G ⋙ E` carries a twist
`θ'` of `C'` to them, then `G` carries `θ'` to `θ`. -/
theorem map_twist_of_comp (G : C' ⥤ C) {E' : C' ≌ A} (hE' : E'.functor = G ⋙ E.functor)
    (t : 𝟙 A ≅ 𝟙 A) {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 C' ≅ 𝟭 C'}
    (h : ∀ X : C, E.functor.map (θ.hom.app X) = (appIso t (E.functor.obj X)).hom)
    (h' : ∀ X : C', E'.functor.map (θ'.hom.app X) = (appIso t (E'.functor.obj X)).hom)
    (X : C') : G.map (θ'.hom.app X) = θ.hom.app (G.obj X) := by
  obtain ⟨F', inv, un, cu, tri⟩ := E'
  dsimp only at hE'
  subst hE'
  exact E.functor.map_injective ((h' X).trans (h (G.obj X)).symm)

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] in
/-- The components of a 2-cell on the identity of `A` are natural. -/
theorem appIso_natural (t : 𝟙 A ≅ 𝟙 A) {x y : A} (f : x ⟶ y) :
    (appIso t x).hom ≫ f = f ≫ (appIso t y).hom :=
  (NatTrans.naturality t.hom f).symm

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] in
/-- If an equivalence carries a twist `θ` to the components of a 2-cell `t` on the identity of
`A`, then so does every equivalence with an isomorphic functor. -/
theorem twist_of_iso {E' : C ≌ A} (φ : E.functor ≅ E'.functor) (t : 𝟙 A ≅ 𝟙 A)
    {θ : 𝟭 C ≅ 𝟭 C}
    (h : ∀ X : C, E.functor.map (θ.hom.app X) = (appIso t (E.functor.obj X)).hom) (X : C) :
    E'.functor.map (θ.hom.app X) = (appIso t (E'.functor.obj X)).hom := by
  have hφ := φ.hom.naturality (θ.hom.app X)
  rw [h] at hφ
  rw [← cancel_epi (φ.hom.app X), ← appIso_natural]
  exact hφ.symm

section BraidedLinear

omit [Preadditive C'] [Linear k C'] [MonoidalCategory C'] [BraidedCategory C']

/-- The self-braiding of the unit object of `C` gives the identity: the braiding isomorphism of
the cells at the image of the unit object, twice, is the identity. -/
theorem braidObj_unit_of_isBraidedEquivalenceOf (h : V.IsBraidedEquivalenceOf m e α l r c E) :
    (V.braidObj m c (E.functor.obj (𝟙_ C)) (E.functor.obj (𝟙_ C))).hom = 𝟙 _ := by
  obtain ⟨_, _, τ, _, _, _, _, _, hbraid⟩ := h
  have h1 : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id]
  rw [← cancel_epi (τ (𝟙_ C) (𝟙_ C)).hom, Category.comp_id, ← hbraid, h1, E.functor.map_id,
    Category.id_comp]

/-- The braiding isomorphism is linear in the braiding 2-cell. -/
theorem braidObj_scaleCell (a : kˣ) (c : m ≅ V.symmetric.braiding.bApp A A ≫ m) (x y : A) :
    (V.braidObj m (scaleCell a c) x y).hom = (a : k) • (V.braidObj m c x y).hom :=
  Linear.smul_comp _ _ _ _ _ _

variable {V : DeligneSymMonBicat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] in
/-- An object isomorphic to one with trivial self-braiding has trivial self-braiding. -/
theorem braiding_self_of_iso {x y : A} (i : x ≅ y) (h : (β_ y y).hom = 𝟙 _) :
    (β_ x x).hom = 𝟙 _ := by
  rw [← cancel_mono (i.hom ⊗ₘ i.hom), ← BraidedCategory.braiding_naturality, h,
    Category.comp_id, Category.id_comp]

/-- The braiding isomorphism which the cells of a braided category give is trivial exactly
where the self-braiding is. -/
theorem braidObj_self_eq_id_iff (K : V.BraidedCells A) (x : A) :
    (V.braidObj K.m K.c x x).hom = 𝟙 _ ↔ (β_ x x).hom = 𝟙 _ := by
  rw [K.braidObj_eq]
  simp only [BraidedCells.braidIso, Iso.trans_hom, Iso.symm_hom]
  constructor <;> intro h
  · simpa using congrArg (fun t => (K.μ x x).hom ≫ t ≫ (K.μ x x).inv) h
  · simp [h]

/-- The double braiding cell at `x ⊠ y` is the braiding isomorphism of `(x, y)` followed by that
of `(y, x)`. -/
theorem app_doubleBraid_eq (K : V.BraidedCells A) (x y : A) :
    NatTrans.app (BalancedPseudomonoid.doubleBraid V.symmetric.syllepsis K.m K.c).hom
        (V.box.pure x y) =
      (V.braidObj K.m K.c x y).hom ≫ (V.braidObj K.m K.c y x).hom := by
  rw [K.app_doubleBraid, K.braidObj_eq, K.braidObj_eq]
  simp [BraidedCells.braidIso]

/-- The product of two objects isomorphic to the unit object is not zero when the unit object is
not. -/
theorem id_mul_ne_zero (h1 : 𝟙 (𝟙_ A.carrier) ≠ 0) (K : V.BraidedCells A) {x y : A}
    (i : x ≅ 𝟙_ A.carrier) (j : y ≅ 𝟙_ A.carrier) : 𝟙 (V.mulObj K.m x y) ≠ 0 := fun h0 => by
  let f : V.mulObj K.m x y ≅ 𝟙_ A.carrier :=
    (K.μ x y).symm ≪≫ MonoidalCategory.tensorIso i j ≪≫ λ_ (𝟙_ A.carrier)
  apply h1
  rw [← f.inv_hom_id, ← Category.id_comp f.hom, h0, Limits.zero_comp, Limits.comp_zero]

/-- Cells which differ from those of a braided category by a scalar `a ≠ 1` on the braiding
2-cell alone give no braided monoidal category at all: no equivalence from any braided category
satisfies the relation. -/
theorem not_isBraidedEquivalenceOf_scaled_braiding (h1 : 𝟙 (𝟙_ A.carrier) ≠ 0)
    (K : V.BraidedCells A) {a : kˣ} (ha : a ≠ 1) (E : C ≌ A) :
    ¬ V.IsBraidedEquivalenceOf K.m K.e K.α K.l K.r (scaleCell a K.c) E := fun h => by
  have h2 := braidObj_unit_of_isBraidedEquivalenceOf V h
  obtain ⟨_, _, _, ε, _⟩ := h
  let x := E.functor.obj (𝟙_ C)
  let i : x ≅ 𝟙_ A.carrier := ε ≪≫ K.ν.symm
  rw [braidObj_scaleCell, (braidObj_self_eq_id_iff K x).2 (braiding_self_of_iso i
    (by rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id]))] at h2
  have h3 : ((a : k) - 1) • 𝟙 (V.mulObj K.m x x) = 0 := by
    rw [sub_smul, one_smul, h2, sub_self]
  exact id_mul_ne_zero h1 K i i
    ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 fun e => ha (Units.ext e)))

/-- Cells which differ from those of a braided category by a scalar `a ≠ 1` on the associator
2-cell alone give no braided monoidal category at all: the triangle fails. -/
theorem not_isBraidedEquivalenceOf_scaled_associator (h1 : 𝟙 (𝟙_ A.carrier) ≠ 0)
    (K : V.BraidedCells A) {a : kˣ} (ha : a ≠ 1) (E : C ≌ A) :
    ¬ V.IsBraidedEquivalenceOf K.m K.e (scaleCell a K.α) K.l K.r K.c E := fun h => by
  have h2 := triangle_of_isBraidedEquivalenceOf V h (𝟙_ C) (𝟙_ C)
  obtain ⟨_, _, _, ε, _⟩ := h
  let x := E.functor.obj (𝟙_ C)
  let i : x ≅ 𝟙_ A.carrier := ε ≪≫ K.ν.symm
  have hs : (V.assocObj K.m (scaleCell a K.α) x (K.e.functor.obj V.unitObj) x).hom =
      (a : k) • (V.assocObj K.m K.α x (K.e.functor.obj V.unitObj) x).hom := by
    simp only [assocObj, Iso.trans_hom, appIso_scaleCell_hom]
    erw [Linear.smul_comp, Linear.comp_smul]
  let f := mulIso V K.m (V.rightUnitObj K.m K.e K.r x) (Iso.refl x)
  have h3 : (V.assocObj K.m K.α x (K.e.functor.obj V.unitObj) x).hom ≫
      V.mulHom K.m (𝟙 x) (V.leftUnitObj K.m K.e K.l x).hom = f.hom := by
    rw [K.assocObj_eq, K.leftUnitObj_eq]
    refine (congrArg Iso.hom (K.triangle_obj x x)).trans ?_
    rw [← K.rightUnitObj_eq]
    rfl
  rw [hs, Linear.smul_comp, h3] at h2
  change (a : k) • f.hom = f.hom at h2
  have h4 : ((a : k) - 1) • f.hom = 0 := by rw [sub_smul, one_smul, h2, sub_self]
  have h5 := (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 fun e => ha (Units.ext e))
  refine id_mul_ne_zero h1 K i i ?_
  rw [← f.inv_hom_id, h5, Limits.comp_zero]

/-- Cells which differ from those of a braided category by a scalar `a ≠ 1` on the left unit
2-cell alone give no braided monoidal category at all: the triangle fails. -/
theorem not_isBraidedEquivalenceOf_scaled_leftUnitor (h1 : 𝟙 (𝟙_ A.carrier) ≠ 0)
    (K : V.BraidedCells A) {a : kˣ} (ha : a ≠ 1) (E : C ≌ A) :
    ¬ V.IsBraidedEquivalenceOf K.m K.e K.α (scaleCell a K.l) K.r K.c E := fun h => by
  have h2 := triangle_of_isBraidedEquivalenceOf V h (𝟙_ C) (𝟙_ C)
  obtain ⟨_, _, _, ε, _⟩ := h
  let x := E.functor.obj (𝟙_ C)
  let i : x ≅ 𝟙_ A.carrier := ε ≪≫ K.ν.symm
  have hs : (V.leftUnitObj K.m K.e (scaleCell a K.l) x).hom =
      (a : k) • (V.leftUnitObj K.m K.e K.l x).hom := by
    simp only [leftUnitObj, Iso.trans_hom, appIso_scaleCell_hom]
    erw [Linear.smul_comp, Linear.comp_smul]
  have hm : V.mulHom K.m (𝟙 x) ((a : k) • (V.leftUnitObj K.m K.e K.l x).hom) =
      (a : k) • V.mulHom K.m (𝟙 x) (V.leftUnitObj K.m K.e K.l x).hom := by
    obtain ⟨w, hw⟩ := (V.box.isDeligneProduct A A).exists_homEquiv x x _ x
    have := TensorCat.map_smul_right_of_tmul w.toLinearMap hw (a : k) (𝟙 x)
      (V.leftUnitObj K.m K.e K.l x).hom
    exact (congrArg K.m.functor.map this).trans (Functor.map_smul _ _ _)
  let f := mulIso V K.m (V.rightUnitObj K.m K.e K.r x) (Iso.refl x)
  have h3 : (V.assocObj K.m K.α x (K.e.functor.obj V.unitObj) x).hom ≫
      V.mulHom K.m (𝟙 x) (V.leftUnitObj K.m K.e K.l x).hom = f.hom := by
    rw [K.assocObj_eq, K.leftUnitObj_eq]
    refine (congrArg Iso.hom (K.triangle_obj x x)).trans ?_
    rw [← K.rightUnitObj_eq]
    rfl
  rw [hs, hm, Linear.comp_smul, h3] at h2
  change (a : k) • f.hom = f.hom at h2
  have h4 : ((a : k) - 1) • f.hom = 0 := by rw [sub_smul, one_smul, h2, sub_self]
  have h5 := (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 fun e => ha (Units.ext e))
  refine id_mul_ne_zero h1 K i i ?_
  rw [← f.inv_hom_id, h5, Limits.comp_zero]

/-- Cells which differ from those of a braided category by a scalar `a ≠ 1` on the right unit
2-cell alone give no braided monoidal category at all: the triangle fails. -/
theorem not_isBraidedEquivalenceOf_scaled_rightUnitor (h1 : 𝟙 (𝟙_ A.carrier) ≠ 0)
    (K : V.BraidedCells A) {a : kˣ} (ha : a ≠ 1) (E : C ≌ A) :
    ¬ V.IsBraidedEquivalenceOf K.m K.e K.α K.l (scaleCell a K.r) K.c E := fun h => by
  have h2 := triangle_of_isBraidedEquivalenceOf V h (𝟙_ C) (𝟙_ C)
  obtain ⟨_, _, _, ε, _⟩ := h
  let x := E.functor.obj (𝟙_ C)
  let i : x ≅ 𝟙_ A.carrier := ε ≪≫ K.ν.symm
  have hs : (V.rightUnitObj K.m K.e (scaleCell a K.r) x).hom =
      (a : k) • (V.rightUnitObj K.m K.e K.r x).hom := by
    simp only [rightUnitObj, Iso.trans_hom, appIso_scaleCell_hom]
    erw [Linear.smul_comp, Linear.comp_smul]
  have hm : V.mulHom K.m ((a : k) • (V.rightUnitObj K.m K.e K.r x).hom) (𝟙 x) =
      (a : k) • V.mulHom K.m (V.rightUnitObj K.m K.e K.r x).hom (𝟙 x) := by
    obtain ⟨w, hw⟩ := (V.box.isDeligneProduct A A).exists_homEquiv _ x x x
    have := TensorCat.map_smul_left_of_tmul w.toLinearMap hw (a : k)
      (V.rightUnitObj K.m K.e K.r x).hom (𝟙 x)
    exact (congrArg K.m.functor.map this).trans (Functor.map_smul _ _ _)
  let f := mulIso V K.m (V.rightUnitObj K.m K.e K.r x) (Iso.refl x)
  have h3 : (V.assocObj K.m K.α x (K.e.functor.obj V.unitObj) x).hom ≫
      V.mulHom K.m (𝟙 x) (V.leftUnitObj K.m K.e K.l x).hom = f.hom := by
    rw [K.assocObj_eq, K.leftUnitObj_eq]
    refine (congrArg Iso.hom (K.triangle_obj x x)).trans ?_
    rw [← K.rightUnitObj_eq]
    rfl
  rw [hs, hm, h3] at h2
  change f.hom = (a : k) • f.hom at h2
  have h4 : ((a : k) - 1) • f.hom = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
  have h5 := (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 fun e => ha (Units.ext e))
  refine id_mul_ne_zero h1 K i i ?_
  rw [← f.inv_hom_id, h5, Limits.comp_zero]

variable [MonoidalPreadditive A] [MonoidalLinear k A]

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] in
/-- Every finite semisimple braided monoidal linear category is the braided category of some
cells: the identity functor satisfies the relation. -/
theorem exists_cells_isBraidedEquivalenceOf (V : DeligneSymMonBicat.{w, v, u} k) :
    ∃ (m : V.monoidal.tensorObj A A ⟶ A) (e : V.monoidal.tensorUnit.unit ⟶ A)
      (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
        V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
      (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
      (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A)
      (c : m ≅ V.symmetric.braiding.bApp A A ≫ m),
      V.IsBraidedEquivalenceOf m e α l r c (CategoryTheory.Equivalence.refl (C := A.carrier)) :=
  (V.nonempty_braidedCells A).elim fun K =>
    ⟨K.m, K.e, K.α, K.l, K.r, K.c, K.isBraidedEquivalenceOf_refl⟩

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] in
/-- Every finite semisimple balanced braided monoidal linear category is the balanced category
of the image of a balanced pseudomonoid, under the identity homomorphism. -/
theorem exists_isBalancedCategoryOfImage (V : DeligneSymMonBicat.{w, v, u} k)
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ) :
    ∃ P : BalancedPseudomonoid V.toSymMonBicat,
      V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat) P A.carrier θ :=
  (V.nonempty_braidedCells A).elim fun K =>
    ⟨K.balancedPseudomonoid hθ, K.isBalancedCategoryOfImage_idHom hθ⟩

end BraidedLinear

/-- The converse of `exists_cells_isBraidedEquivalenceOf`: cells which satisfy the pentagon,
triangle and hexagon equations of a braided pseudomonoid make a braided monoidal category of
`A`, for which the identity of `A` is a braided monoidal equivalence. -/
theorem exists_category_isBraidedEquivalenceOf {k : Type w} [Field k]
    (V : DeligneSymMonBicat.{w, v, u} k) {A : FinSemisimpleLinCat.{w, v, u} k}
    {m : V.monoidal.tensorObj A A ⟶ A} {e : V.monoidal.tensorUnit.unit ⟶ A}
    {α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
      V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m}
    {l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A}
    {r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A}
    {c : m ≅ V.symmetric.braiding.bApp A A ≫ m}
    (hp : Pseudomonoid.PentagonLaw V.monoidal.pentagonator m α)
    (ht : Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r)
    (hh : BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators m α c)
    (hh' : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators m α c) :
    ∃ (_ : MonoidalCategory A.carrier) (_ : BraidedCategory A.carrier),
      V.IsBraidedEquivalenceOf m e α l r c (CategoryTheory.Equivalence.refl (C := A.carrier)) :=
  have ⟨i, j, _, h⟩ := V.exists_isBraidedEquivalenceOf_refl hp ht hh hh'
  ⟨i, j, h⟩

/-- Every balanced pseudomonoid of `LinCat^ss_k` has a balanced category of its image under the
identity homomorphism, on its own underlying category. -/
theorem exists_balancedCategory_of_pseudomonoid {k : Type w} [Field k]
    (V : DeligneSymMonBicat.{w, v, u} k) (P : BalancedPseudomonoid V.toSymMonBicat) :
    ∃ (_ : MonoidalCategory (V.carrierObj P).carrier)
      (_ : BraidedCategory (V.carrierObj P).carrier)
      (θ : 𝟭 (V.carrierObj P).carrier ≅ 𝟭 (V.carrierObj P).carrier),
      V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat) P
        (V.carrierObj P).carrier θ :=
  V.exists_isBalancedCategoryOfImage_idHom P

section Image

variable {M : SymMonBicat.{w₁, v₁, u₁}} {Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat}
  {P : BalancedPseudomonoid M}

/-- Invariance of the balanced category of the image: if `C` with the twist `θ` is the balanced
braided monoidal category of the image of `P` under `Z`, and `G : C' ≌ C` is a `k`-linear
braided monoidal equivalence which carries a twist `θ'` of `C'` to `θ`, then `C'` with `θ'` is
the balanced braided monoidal category of the image of `P` under `Z`. -/
theorem isBalancedCategoryOfImage_of_braided (G : C' ≌ C) [G.functor.Braided]
    [G.functor.Additive] [G.functor.Linear k] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 C' ≅ 𝟭 C'}
    (hθ : ∀ X : C', G.functor.map (θ'.hom.app X) = θ.hom.app (G.functor.obj X))
    (h : V.IsBalancedCategoryOfImage Z P C θ) : V.IsBalancedCategoryOfImage Z P C' θ' := by
  obtain ⟨hT, E, hA, hL, hE, ht⟩ := h
  refine ⟨TensorCat.IsTwist.of_preservesTwist G.functor hθ hT, G.trans E,
    inferInstanceAs (G.functor ⋙ E.functor).Additive,
    inferInstanceAs ((G.functor ⋙ E.functor).Linear k),
    isBraidedEquivalenceOf_of_comp V G.functor rfl hE, fun X => ?_⟩
  exact (congrArg E.functor.map (hθ X)).trans (ht (G.functor.obj X))

/-- The balanced category of the image is a braided monoidal category of the image: forgetting
the twist leaves an equivalence which is braided monoidal for the image structure. -/
theorem exists_isBraidedEquivalenceOfImage {θ : 𝟭 C ≅ 𝟭 C}
    (h : V.IsBalancedCategoryOfImage Z P C θ) :
    ∃ E : C ≌ V.imageObj Z P.carrier, V.IsBraidedEquivalenceOfImage Z P E :=
  h.2.imp fun _ ⟨_, _, hE, _⟩ => hE

/-- Uniqueness of the balanced category of the image: two braided monoidal `k`-linear
categories with twists which both are the balanced braided monoidal category of the image of
`P` under `Z` are equivalent by a `k`-linear equivalence which has the structure of a braided
monoidal functor and carries the one twist to the other. -/
theorem exists_braided_equivalence_of_isBalancedCategoryOfImage {θ : 𝟭 C ≅ 𝟭 C}
    {θ' : 𝟭 C' ≅ 𝟭 C'} (h : V.IsBalancedCategoryOfImage Z P C θ)
    (h' : V.IsBalancedCategoryOfImage Z P C' θ') :
    ∃ G : C' ≌ C, G.functor.Additive ∧ G.functor.Linear k ∧ Nonempty G.functor.Braided ∧
      ∀ X : C', G.functor.map (θ'.hom.app X) = θ.hom.app (G.functor.obj X) := by
  obtain ⟨-, E, -, -, hE, ht⟩ := h
  obtain ⟨-, E', -, -, hE', ht'⟩ := h'
  refine ⟨E'.trans E.symm, ?_, ?_, nonempty_braided_trans_symm V hE hE', ?_⟩
  · obtain ⟨_, _, -⟩ := hE
    obtain ⟨_, _, -⟩ := hE'
    exact inferInstanceAs (E'.functor ⋙ E.inverse).Additive
  · obtain ⟨_, _, -⟩ := hE
    obtain ⟨_, _, -⟩ := hE'
    exact inferInstanceAs ((E'.functor ⋙ E.inverse).Linear k)
  · exact map_twist_of_comp (A := V.imageObj Z P.carrier) (E'.trans E.symm).functor
      (E' := (E'.trans E.symm).trans E) rfl (Z.mapTwist P.twist) ht
      (twist_of_iso (transSymmTransIso E E') (Z.mapTwist P.twist) ht')

/-- The balanced category of the image is a notion of ribbon equivalence classes: of two
ribbon equivalent `k`-linear ribbon categories, the one is the balanced braided monoidal category
of the image of `P` under `Z` exactly when the other is. -/
theorem isBalancedCategoryOfImage_iff_of_isRibbonEquivalent [RightRigidCategory C]
    [RightRigidCategory C'] {θ : 𝟭 C ≅ 𝟭 C}
    {θ' : 𝟭 C' ≅ 𝟭 C'} (h : TensorCat.IsRibbonEquivalent k θ' θ) :
    V.IsBalancedCategoryOfImage Z P C' θ' ↔ V.IsBalancedCategoryOfImage Z P C θ := by
  obtain ⟨-, -, G, _, _, _, hG⟩ := TensorCat.isRibbonEquivalent_iff_exists_equivalence.1 h
  obtain ⟨-, -, G', _, _, _, hG'⟩ :=
    TensorCat.isRibbonEquivalent_iff_exists_equivalence.1 h.symm
  exact ⟨isBalancedCategoryOfImage_of_braided V G' hG',
    isBalancedCategoryOfImage_of_braided V G hG⟩

/-- Two braided monoidal `k`-linear categories with duals and twists that both are the balanced
braided monoidal category of the image of `P` under `Z` are ribbon equivalent, when the twist of
the one is a ribbon structure; the other is one then as well. -/
theorem isRibbonEquivalent_of_isBalancedCategoryOfImage [RightRigidCategory C]
    [RightRigidCategory C'] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 C' ≅ 𝟭 C'} (hθ' : TensorCat.IsRibbon θ')
    (h : V.IsBalancedCategoryOfImage Z P C θ) (h' : V.IsBalancedCategoryOfImage Z P C' θ') :
    TensorCat.IsRibbonEquivalent k θ' θ := by
  obtain ⟨G, hA, hL, ⟨hB⟩, hG⟩ := exists_braided_equivalence_of_isBalancedCategoryOfImage V h h'
  exact TensorCat.isRibbonEquivalent_iff_exists_equivalence.2 ⟨hθ',
    (TensorCat.isRibbon_iff_of_preservesTwist G.functor hG).1 hθ', G, hB, hA, hL, hG⟩

/-- The first equation (18) of a balanced braided monoidal category holds in the balanced
category of the image: `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`, the composite being
written in the order of composition. -/
theorem app_tensor_of_isBalancedCategoryOfImage {θ : 𝟭 C ≅ 𝟭 C}
    (h : V.IsBalancedCategoryOfImage Z P C θ) (X Y : C) :
    θ.hom.app (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) :=
  h.1 X Y

/-- The second equation (18) of a balanced braided monoidal category holds in the balanced
category of the image: the twist of the unit object is the identity. -/
theorem app_unit_of_isBalancedCategoryOfImage {θ : 𝟭 C ≅ 𝟭 C}
    (h : V.IsBalancedCategoryOfImage Z P C θ) : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) :=
  BalancedCategory.twist_unit_of_tensor (fun X => θ.app X) (fun f => θ.hom.naturality f)
    (fun X Y => h.1 X Y)

/-- The balanced category of the image is a balanced braided monoidal category in the sense of
`CategoryTheory.BalancedCategory`: the category `C` has such a structure whose twist is `θ`. -/
theorem exists_balancedCategory_of_isBalancedCategoryOfImage {θ : 𝟭 C ≅ 𝟭 C}
    (h : V.IsBalancedCategoryOfImage Z P C θ) :
    ∃ B : BalancedCategory C, ∀ X : C, (B.twist X).hom = θ.hom.app X :=
  ⟨{ twist := fun X => θ.app X
     twist_naturality := fun f => θ.hom.naturality f
     twist_tensor := fun X Y => h.1 X Y }, fun _ => rfl⟩

/-- The multiplication by a scalar other than `1` is not the twist of the balanced category of
the image, on any braided monoidal `k`-linear category whose unit object is not zero: it is
not a twist. -/
theorem not_isBalancedCategoryOfImage_smulAut [MonoidalPreadditive C] [MonoidalLinear k C]
    (h1 : 𝟙 (𝟙_ C) ≠ 0) {u : kˣ} (hu : u ≠ 1) :
    ¬ V.IsBalancedCategoryOfImage Z P C (TensorCat.smulAut k C u) :=
  fun h => TensorCat.not_isTwist_smulAut h1 hu h.1

end Image

/-- The finite-dimensional rational vector spaces with the multiplication by `-1` on every
object are not the balanced category of the image of a balanced pseudomonoid, whatever the
homomorphism and the pseudomonoid: the multiplication by `-1` is not a twist. -/
theorem not_isBalancedCategoryOfImage_fgModuleCat (V : DeligneSymMonBicat.{0, 0, 1} ℚ)
    {M : SymMonBicat.{w₁, v₁, u₁}} (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat)
    (P : BalancedPseudomonoid M) :
    ¬ V.IsBalancedCategoryOfImage Z P (FGModuleCat.{0} ℚ)
      (TensorCat.smulAut ℚ (FGModuleCat.{0} ℚ) (-1)) :=
  not_isBalancedCategoryOfImage_smulAut V (TensorCat.fgModuleCat_id_tensorUnit_ne_zero ℚ)
    (by decide)

section SuperVectorSpaces

open PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

/-- Over `ℂ` there is a Deligne structure to which the examples below apply. -/
theorem nonempty_deligneSymMonBicat_complex : Nonempty (DeligneSymMonBicat.{0, 0, 1} ℂ) :=
  inferInstance

/-- Super vector spaces are the braided category of cells in the bicategory `LinCat^ss_ℂ` with
the Deligne product. -/
theorem sVec_exists_isBraidedEquivalenceOf (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    ∃ K : V.BraidedCells sVecObj,
      V.IsBraidedEquivalenceOf K.m K.e K.α K.l K.r K.c
        (CategoryTheory.Equivalence.refl (C := SVecFD)) :=
  (V.nonempty_braidedCells sVecObj).elim fun K =>
    ⟨K, K.isBraidedEquivalenceOf_refl⟩

/-- In super vector spaces the cells give the odd line the self-braiding `-1`. -/
theorem braidObj_odd (V : DeligneSymMonBicat.{0, 0, 1} ℂ) (K : V.BraidedCells sVecObj) :
    (V.braidObj K.m K.c SVecFD.odd SVecFD.odd).hom = -𝟙 _ := by
  rw [K.braidObj_eq]
  simp [BraidedCells.braidIso, SVecFD.braiding_odd]

/-- With the doubled braiding 2-cell the odd line gets the self-braiding `-2`, not `-1/2`: the
braiding isomorphism is read from the 2-cell, not from its inverse. -/
theorem braidObj_two_smul_odd (V : DeligneSymMonBicat.{0, 0, 1} ℂ) (K : V.BraidedCells sVecObj) :
    (V.braidObj K.m (scaleCell (Units.mk0 (2 : ℂ) two_ne_zero) K.c) SVecFD.odd SVecFD.odd).hom =
      (-2 : ℂ) • 𝟙 (K.mul SVecFD.odd SVecFD.odd) := by
  rw [braidObj_scaleCell, braidObj_odd V K, smul_neg, neg_smul]
  rfl

/-- The cells of super vector spaces with the negated braiding 2-cell, the same product, unit,
associator and unitors, are not those of super vector spaces: no equivalence is braided for
them.  The double braiding of the two is the same. -/
theorem not_isBraidedEquivalenceOf_neg_braiding (V : DeligneSymMonBicat.{0, 0, 1} ℂ)
    (K : V.BraidedCells sVecObj) (E : SVecFD ≌ sVecObj.carrier) :
    ¬ V.IsBraidedEquivalenceOf K.m K.e K.α K.l K.r (scaleCell (-1) K.c) E :=
  not_isBraidedEquivalenceOf_scaled_braiding (A := sVecObj) (id_nonzero (𝟙_ SVecFD)) K
    (fun h => by norm_num [Units.ext_iff] at h) E

/-- The cells of super vector spaces with the negated associator 2-cell are not those of super
vector spaces: no equivalence is monoidal for them. -/
theorem not_isBraidedEquivalenceOf_neg_associator (V : DeligneSymMonBicat.{0, 0, 1} ℂ)
    (K : V.BraidedCells sVecObj) (E : SVecFD ≌ sVecObj.carrier) :
    ¬ V.IsBraidedEquivalenceOf K.m K.e (scaleCell (-1) K.α) K.l K.r K.c E :=
  not_isBraidedEquivalenceOf_scaled_associator (A := sVecObj) (id_nonzero (𝟙_ SVecFD)) K
    (fun h => by norm_num [Units.ext_iff] at h) E

/-- The cells of super vector spaces with the negated left unit 2-cell are not those of super
vector spaces: the left unitor is read from that cell. -/
theorem not_isBraidedEquivalenceOf_neg_leftUnitor (V : DeligneSymMonBicat.{0, 0, 1} ℂ)
    (K : V.BraidedCells sVecObj) (E : SVecFD ≌ sVecObj.carrier) :
    ¬ V.IsBraidedEquivalenceOf K.m K.e K.α (scaleCell (-1) K.l) K.r K.c E :=
  not_isBraidedEquivalenceOf_scaled_leftUnitor (A := sVecObj) (id_nonzero (𝟙_ SVecFD)) K
    (fun h => by norm_num [Units.ext_iff] at h) E

/-- The cells of super vector spaces with the negated right unit 2-cell are not those of super
vector spaces: the right unitor is read from that cell. -/
theorem not_isBraidedEquivalenceOf_neg_rightUnitor (V : DeligneSymMonBicat.{0, 0, 1} ℂ)
    (K : V.BraidedCells sVecObj) (E : SVecFD ≌ sVecObj.carrier) :
    ¬ V.IsBraidedEquivalenceOf K.m K.e K.α K.l (scaleCell (-1) K.r) K.c E :=
  not_isBraidedEquivalenceOf_scaled_rightUnitor (A := sVecObj) (id_nonzero (𝟙_ SVecFD)) K
    (fun h => by norm_num [Units.ext_iff] at h) E

/-- The representations of `ℤ/2`, monoidally equivalent to super vector spaces, are not braided
monoidally equivalent to the category which the cells of super vector spaces give. -/
theorem not_isBraidedEquivalenceOf_repZ2 (V : DeligneSymMonBicat.{0, 0, 1} ℂ)
    (K : V.BraidedCells sVecObj) (E : RepZ2FD ≌ sVecObj.carrier) :
    ¬ V.IsBraidedEquivalenceOf K.m K.e K.α K.l K.r K.c E := fun h => by
  obtain ⟨_, _, τ, ε, _, _, _, _, hbraid⟩ := h
  let x : SVecFD := E.functor.obj RepZ2FD.odd
  have hb : (β_ x x).hom = 𝟙 _ := by
    refine (braidObj_self_eq_id_iff K x).1 ?_
    rw [← cancel_epi (τ RepZ2FD.odd RepZ2FD.odd).hom, Category.comp_id, ← hbraid,
      RepZ2FD.braiding_odd, E.functor.map_id, Category.id_comp]
  have hx : Simple x := by
    have hi : Simple (E.inverse.obj x) :=
      have : Simple ((𝟭 RepZ2FD).obj RepZ2FD.odd) :=
        GMat.simple_simpleObj (σ := trivialSign) _
      Simple.of_iso (E.unitIso.app RepZ2FD.odd).symm
    exact E.inverse.simple_of_simple_obj _
  obtain ⟨g, ⟨i⟩⟩ := GMat.exists_iso_simpleObj x
  have hg : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  rcases hg g with rfl | rfl
  · let j : E.functor.obj RepZ2FD.odd ≅ E.functor.obj (𝟙_ RepZ2FD) := i ≪≫ K.ν ≪≫ ε.symm
    have hd := GMat.deg_eq_of_iso (E.functor.preimageIso j) PUnit.unit PUnit.unit
    exact absurd hd (by decide : (1 : ZMod 2) ≠ 0)
  · exact SVecFD.braiding_odd_ne_id (braiding_self_of_iso (A := sVecObj) i.symm hb)

/-- Super vector spaces with the parity are the balanced category of the image of a balanced
pseudomonoid. -/
theorem sVec_exists_isBalancedCategoryOfImage (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    ∃ P : BalancedPseudomonoid V.toSymMonBicat,
      V.IsBalancedCategoryOfImage
        (SymMonBicat.idHom V.toSymMonBicat) P SVecFD
        SVecFD.parityTwist :=
  exists_isBalancedCategoryOfImage (A := sVecObj) V
    SVecFD.isTwist_parityTwist

/-- Finite-dimensional complex vector spaces with the identity as twist are the balanced category
of the image of a balanced pseudomonoid: the category which a field theory with one-dimensional
state spaces gives to the circle. -/
theorem vect_exists_isBalancedCategoryOfImage (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    ∃ P : BalancedPseudomonoid V.toSymMonBicat,
      V.IsBalancedCategoryOfImage
        (SymMonBicat.idHom V.toSymMonBicat) P (FGModuleCat.{0} ℂ)
        (Iso.refl _) :=
  let A : FinSemisimpleLinCat.{0, 0, 1} ℂ :=
    { carrier := FGModuleCat.{0} ℂ
      homFinite := ⟨fun _ _ => inferInstance⟩
      finiteSemisimple := isFiniteSemisimpleCategory_fgModuleCat ℂ }
  exists_isBalancedCategoryOfImage (A := A) V
    (TensorCat.isTwist_refl_of_symmetric (C := FGModuleCat.{0} ℂ))

/-- Super vector spaces with the identity as twist, a balanced category as well, are not the
balanced category of the image of their pseudomonoid with the parity as twist: no equivalence
carries the one twist to the other. -/
theorem not_isBalancedCategoryOfImage_refl (V : DeligneSymMonBicat.{0, 0, 1} ℂ)
    (K : V.BraidedCells sVecObj) :
    ¬ V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat)
        (K.balancedPseudomonoid SVecFD.isTwist_parityTwist) SVecFD (Iso.refl _) := by
  rintro ⟨-, E, -, -, -, ht⟩
  let j : sVecObj.carrier := SVecFD.odd
  let F : SVecFD ≌ sVecObj.carrier := E
  let i : F.functor.obj (F.inverse.obj j) ≅ j := F.counitIso.app j
  have h := (ht (F.inverse.obj j)).trans
    (V.appIso_mapTwist_id (twistCell (A := sVecObj) SVecFD.parityTwist) _)
  rw [Iso.refl_hom, NatTrans.id_app, E.functor.map_id] at h
  have hn : i.hom ≫ SVecFD.parityTwist.hom.app SVecFD.odd =
      SVecFD.parityTwist.hom.app (F.functor.obj (F.inverse.obj j)) ≫ i.hom :=
    SVecFD.parityTwist.hom.naturality i.hom
  refine SVecFD.parityTwist_odd_ne ?_
  rw [← cancel_epi i.hom, hn]
  exact (congrArg (· ≫ i.hom) h.symm).trans ((Category.id_comp _).trans
    (Category.comp_id _).symm)

end SuperVectorSpaces

section FieldTheory

open BordismB

/-- For a field theory `Z` on the oriented bordism bicategory and a pseudomonoid which is the
circle with the pair of pants and the disc, forgetting the twist of the balanced category of the
image gives the braided monoidal category of the circle of `Z`. -/
theorem isBraidedCircleCategory_of_circle
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
    {P : BalancedPseudomonoid (BordismBicat 1)}
    (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P) {θ : 𝟭 C ≅ 𝟭 C}
    (h : V.IsBalancedCategoryOfImage Z P C θ) : BordismBicat.IsBraidedCircleCategory V Z C :=
  let ⟨_, E, _, _, hE, _⟩ := h
  ⟨P, E, hP, hE⟩

end FieldTheory

section Semion

open TensorCat TensorCat.VecG groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The semion category, a modular tensor category, with its twist `i` is the balanced category
of the image of a balanced pseudomonoid. -/
theorem semion_exists_isBalancedCategoryOfImage (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    TensorCat.IsModular ℂ (twist semion) ∧ ∃ P : BalancedPseudomonoid V.toSymMonBicat,
      V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat) P
        (VecG ℂ (toCocycle semion)) (twist semion) :=
  ⟨isModular_semion, exists_isBalancedCategoryOfImage (A := semionObj) V (isTwist_twist semion)⟩

/-- The semion category with the twist `-i`, a balanced category as well, is not the balanced
category of the image of the pseudomonoid with the twist `i`: the twist of the category goes to
the twist of the image, not to its inverse. -/
theorem not_isBalancedCategoryOfImage_semionConjTwist (V : DeligneSymMonBicat.{0, 0, 1} ℂ)
    (K : V.BraidedCells semionObj) :
    ¬ V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat)
        (K.balancedPseudomonoid (isTwist_twist semion)) (VecG ℂ (toCocycle semion))
        semionConjTwist := by
  rintro ⟨-, E, hA, hL, -, ht⟩
  let F : VecG ℂ (toCocycle semion) ⥤ VecG ℂ (toCocycle semion) := E.functor
  have : F.Additive := hA
  have : F.Linear ℂ := hL
  have : F.IsEquivalence := E.isEquivalence_functor
  exact semion_no_equivalence_twist_conjTwist F fun X => (ht X).trans
    (V.appIso_mapTwist_id (twistCell (A := semionObj) (twist semion)) _)

end Semion

section Complex

open PointedFusion TensorCat TensorCat.VecG groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped PointedFusion.HMat PointedFusion.GMat

/-- A Deligne structure on the finite semisimple `ℂ`-linear categories exists in which cells make
super vector spaces their braided category, and cells with the negated braiding do not. -/
theorem complex_exists_isBraidedEquivalenceOf :
    ∃ (V : DeligneSymMonBicat.{0, 0, 1} ℂ) (K : V.BraidedCells sVecObj),
      V.IsBraidedEquivalenceOf K.m K.e K.α K.l K.r K.c
          (CategoryTheory.Equivalence.refl (C := SVecFD)) ∧
        ∀ E : SVecFD ≌ sVecObj.carrier,
          ¬ V.IsBraidedEquivalenceOf K.m K.e K.α K.l K.r (scaleCell (-1) K.c) E :=
  let ⟨V⟩ := nonempty_deligneSymMonBicat_complex
  let ⟨K⟩ := V.nonempty_braidedCells sVecObj
  ⟨V, K, K.isBraidedEquivalenceOf_refl,
    fun E => not_isBraidedEquivalenceOf_neg_braiding V K E⟩

/-- A Deligne structure and a balanced pseudomonoid in it exist whose balanced category of the
image is the semion category with the twist `i` and not with the twist `-i`; the same structure
has one for super vector spaces with the parity. -/
theorem complex_exists_isBalancedCategoryOfImage :
    ∃ V : DeligneSymMonBicat.{0, 0, 1} ℂ,
      (∃ P : BalancedPseudomonoid V.toSymMonBicat,
        V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat) P
            (VecG ℂ (toCocycle semion)) (twist semion) ∧
          ¬ V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat) P
            (VecG ℂ (toCocycle semion)) semionConjTwist) ∧
      ∃ P : BalancedPseudomonoid V.toSymMonBicat,
        V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat) P SVecFD
            SVecFD.parityTwist ∧
          ¬ V.IsBalancedCategoryOfImage (SymMonBicat.idHom V.toSymMonBicat) P SVecFD
            (Iso.refl _) :=
  let ⟨V⟩ := nonempty_deligneSymMonBicat_complex
  let ⟨K⟩ := V.nonempty_braidedCells semionObj
  let ⟨K'⟩ := V.nonempty_braidedCells sVecObj
  ⟨V, ⟨K.balancedPseudomonoid (isTwist_twist semion),
      K.isBalancedCategoryOfImage_idHom (isTwist_twist semion),
      not_isBalancedCategoryOfImage_semionConjTwist V K⟩,
    K'.balancedPseudomonoid SVecFD.isTwist_parityTwist,
    K'.isBalancedCategoryOfImage_idHom SVecFD.isTwist_parityTwist,
    not_isBalancedCategoryOfImage_refl V K'⟩

end Complex

end CategoryTheory.FinSemisimpleLinCat.PseudomonoidCategorySanity
