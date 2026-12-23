/-
Tensor powers along a monoidal functor.
-/
import Canon.CategoryTheory.Monoidal.Semisimplification
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Tensor powers along a monoidal functor

A monoidal functor `F : C ⥤ D` carries the tensor powers `tensorPow V n` of an object `V` to the
tensor powers of `F.obj V`, up to the isomorphisms `Functor.tensorPowIso`. Conjugation by these
isomorphisms, `Functor.mapTensorPow`, carries the morphisms between tensor powers of `V` to
morphisms between tensor powers of `F.obj V`; it commutes with composition, with tensoring with
`V` on either side, with the braiding and with the evaluation and coevaluation of a duality of
`V` with itself. For a full, faithful and linear functor it is a linear equivalence.

These are the lemmas that carry a basis of the morphisms between the tensor powers of an object,
with its multiplication table, from a category to an envelope of it.
-/

open CategoryTheory MonoidalCategory

universe w v₁ u₁ v₂ u₂

namespace CategoryTheory.Functor

open LaxMonoidal OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (V : C)

/-- The tensor powers of the image of an object under a monoidal functor are the images of its
tensor powers. -/
noncomputable def tensorPowIso : ∀ n : ℕ, tensorPow (F.obj V) n ≅ F.obj (tensorPow V n)
  | 0 => Monoidal.εIso F
  | n + 1 => whiskerLeftIso (F.obj V) (tensorPowIso n) ≪≫ Monoidal.μIso F V (tensorPow V n)

/-- The morphism between tensor powers of the image of `V` that a morphism between tensor powers
of `V` gives. -/
noncomputable def mapTensorPow (n m : ℕ) (f : tensorPow V n ⟶ tensorPow V m) :
    tensorPow (F.obj V) n ⟶ tensorPow (F.obj V) m :=
  (F.tensorPowIso V n).hom ≫ F.map f ≫ (F.tensorPowIso V m).inv

/-- The identity of a tensor power is carried to the identity. -/
theorem mapTensorPow_id (n : ℕ) : F.mapTensorPow V n n (𝟙 _) = 𝟙 _ := by
  simp [mapTensorPow]

/-- Composites of morphisms between tensor powers are carried to composites. -/
theorem mapTensorPow_comp {n m l : ℕ} (f : tensorPow V n ⟶ tensorPow V m)
    (g : tensorPow V m ⟶ tensorPow V l) :
    F.mapTensorPow V n l (f ≫ g) = F.mapTensorPow V n m f ≫ F.mapTensorPow V m l g := by
  simp [mapTensorPow]

/-- Conjugation and tensoring on the left, for any two objects. -/
theorem whiskerLeft_conj_aux {X Y : C} {A B : D} (a : A ≅ F.obj X) (b : B ≅ F.obj Y)
    (f : X ⟶ Y) :
    F.obj V ◁ (a.hom ≫ F.map f ≫ b.inv) =
      (F.obj V ◁ a.hom ≫ μ F V X) ≫ F.map (V ◁ f) ≫ δ F V Y ≫ F.obj V ◁ b.inv := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.map_whiskerLeft,
    Monoidal.μ_δ_assoc]

/-- Tensoring with the image of `V` on the left. -/
theorem whiskerLeft_mapTensorPow {n m : ℕ} (f : tensorPow V n ⟶ tensorPow V m) :
    (F.obj V ◁ F.mapTensorPow V n m f : tensorPow (F.obj V) (n + 1) ⟶ tensorPow (F.obj V) (m + 1)) =
      F.mapTensorPow V (n + 1) (m + 1) (V ◁ f) :=
  whiskerLeft_conj_aux F V (F.tensorPowIso V n) (F.tensorPowIso V m) f

/-- The case `n = 0` of `tensorPowSuccIso_hom_comp_tensorPowIso_hom`, with the tensor powers
written out. -/
theorem tensorPowSuccIso_zero_aux :
    ((λ_ (F.obj V)).hom ≫ (ρ_ (F.obj V)).inv) ≫ F.obj V ◁ ε F ≫ μ F V (𝟙_ C) =
      ε F ▷ F.obj V ≫ μ F (𝟙_ C) V ≫ F.map ((λ_ V).hom ≫ (ρ_ V).inv) := by
  rw [Functor.map_comp, Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv]
  simp [← comp_whiskerRight_assoc]

/-- The inductive step of `tensorPowSuccIso_hom_comp_tensorPowIso_hom`, for any objects in place
of the tensor powers. -/
theorem tensorPowSuccIso_succ_aux {X X' : C} {A A' : D} (a : A ≅ F.obj X) (a' : A' ≅ F.obj X')
    (s : A ⊗ F.obj V ⟶ A') (s' : X ⊗ V ⟶ X')
    (ih : s ≫ a'.hom = a.hom ▷ F.obj V ≫ μ F X V ≫ F.map s') :
    ((α_ (F.obj V) A (F.obj V)).hom ≫ F.obj V ◁ s) ≫ F.obj V ◁ a'.hom ≫ μ F V X' =
      (F.obj V ◁ a.hom ≫ μ F V X) ▷ F.obj V ≫ μ F (V ⊗ X) V ≫
        F.map ((α_ V X V).hom ≫ V ◁ s') := by
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih, Functor.map_comp,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft]
  simp

/-- The isomorphisms `tensorPowSuccIso`, which move the last factor of a tensor power to the
front, are carried to each other. -/
theorem tensorPowSuccIso_hom_comp_tensorPowIso_hom (n : ℕ) :
    (tensorPowSuccIso (F.obj V) n).hom ≫ (F.tensorPowIso V (n + 1)).hom =
      (F.tensorPowIso V n).hom ▷ F.obj V ≫ μ F (tensorPow V n) V ≫
        F.map (tensorPowSuccIso V n).hom := by
  induction n with
  | zero => exact tensorPowSuccIso_zero_aux F V
  | succ n ih =>
    exact tensorPowSuccIso_succ_aux F V (F.tensorPowIso V n) (F.tensorPowIso V (n + 1))
      (tensorPowSuccIso (F.obj V) n).hom (tensorPowSuccIso V n).hom ih

/-- Conjugation and tensoring on the right, for any objects in place of the tensor powers and
any isomorphisms in place of `tensorPowSuccIso` that are carried to each other. -/
theorem whiskerRight_conj_aux {X Y X' Y' : C} {A B A' B' : D} (a : A ≅ F.obj X)
    (b : B ≅ F.obj Y) (a' : A' ≅ F.obj X') (b' : B' ≅ F.obj Y') (s : A ⊗ F.obj V ≅ A')
    (s' : X ⊗ V ≅ X') (r : B ⊗ F.obj V ≅ B') (r' : Y ⊗ V ≅ Y')
    (hs : s.hom ≫ a'.hom = a.hom ▷ F.obj V ≫ μ F X V ≫ F.map s'.hom)
    (hr : r.hom ≫ b'.hom = b.hom ▷ F.obj V ≫ μ F Y V ≫ F.map r'.hom) (f : X ⟶ Y) :
    s.inv ≫ (a.hom ≫ F.map f ≫ b.inv) ▷ F.obj V ≫ r.hom =
      a'.hom ≫ F.map (s'.inv ≫ f ▷ V ≫ r'.hom) ≫ b'.inv := by
  rw [← cancel_epi s.hom, ← cancel_mono b'.hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id, hr]
  rw [reassoc_of% hs, ← Functor.map_comp, Iso.hom_inv_id_assoc, Functor.map_comp,
    ← μ_natural_left_assoc]
  simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]

/-- Tensoring with the image of `V` on the right, the new factor brought to the front. -/
theorem mapTensorPow_whiskerRight {n m : ℕ} (f : tensorPow V n ⟶ tensorPow V m) :
    (tensorPowSuccIso (F.obj V) n).inv ≫ F.mapTensorPow V n m f ▷ F.obj V ≫
        (tensorPowSuccIso (F.obj V) m).hom =
      F.mapTensorPow V (n + 1) (m + 1)
        ((tensorPowSuccIso V n).inv ≫ f ▷ V ≫ (tensorPowSuccIso V m).hom) :=
  whiskerRight_conj_aux F V (F.tensorPowIso V n) (F.tensorPowIso V m) (F.tensorPowIso V (n + 1))
    (F.tensorPowIso V (m + 1)) (tensorPowSuccIso (F.obj V) n) (tensorPowSuccIso V n)
    (tensorPowSuccIso (F.obj V) m) (tensorPowSuccIso V m)
    (tensorPowSuccIso_hom_comp_tensorPowIso_hom F V n)
    (tensorPowSuccIso_hom_comp_tensorPowIso_hom F V m) f

section Unitor

/-- The right unitor of the image of an object, through the structure morphisms of a monoidal
functor and the image of the right unitor. -/
theorem whiskerLeft_ε_comp_μ_comp_map_rightUnitor_hom :
    F.obj V ◁ ε F ≫ μ F V (𝟙_ C) ≫ F.map (ρ_ V).hom = (ρ_ (F.obj V)).hom := by
  rw [Functor.Monoidal.map_rightUnitor, Monoidal.μ_δ_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Monoidal.ε_η, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The inverse of the right unitor of the image of an object, through the image of the inverse
of the right unitor and the structure morphisms of a monoidal functor. -/
theorem map_rightUnitor_inv_comp_δ_comp_whiskerLeft_η :
    F.map (ρ_ V).inv ≫ δ F V (𝟙_ C) ≫ F.obj V ◁ η F = (ρ_ (F.obj V)).inv := by
  rw [Functor.Monoidal.map_rightUnitor_inv, Category.assoc, Category.assoc, Monoidal.μ_δ_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Monoidal.ε_η, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

end Unitor

section Braided

variable [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]

/-- `braiding_mapTensorPow` with the second tensor powers and their comparison isomorphisms
written out. -/
theorem braiding_aux :
    F.obj V ◁ (ρ_ (F.obj V)).hom ≫ (β_ (F.obj V) (F.obj V)).hom ≫ F.obj V ◁ (ρ_ (F.obj V)).inv =
      (F.obj V ◁ (F.obj V ◁ ε F ≫ μ F V (𝟙_ C)) ≫ μ F V (V ⊗ 𝟙_ C)) ≫
        F.map (V ◁ (ρ_ V).hom ≫ (β_ V V).hom ≫ V ◁ (ρ_ V).inv) ≫
          δ F V (V ⊗ 𝟙_ C) ≫ F.obj V ◁ (δ F V (𝟙_ C) ≫ F.obj V ◁ η F) := by
  rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerLeft, Functor.map_braiding,
    ← whiskerLeft_ε_comp_μ_comp_map_rightUnitor_hom F V,
    ← map_rightUnitor_inv_comp_δ_comp_whiskerLeft_η F V]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Monoidal.μ_δ_assoc]

/-- The braiding of the image of `V` with itself, between second tensor powers. -/
theorem braiding_mapTensorPow :
    (F.obj V ◁ (ρ_ (F.obj V)).hom ≫ (β_ (F.obj V) (F.obj V)).hom ≫ F.obj V ◁ (ρ_ (F.obj V)).inv :
      tensorPow (F.obj V) 2 ⟶ tensorPow (F.obj V) 2) =
      F.mapTensorPow V 2 2 (V ◁ (ρ_ V).hom ≫ (β_ V V).hom ≫ V ◁ (ρ_ V).inv) :=
  braiding_aux V F

end Braided

section Duality

variable [ExactPairing V V]

/-- `coevaluation_mapTensorPow` with the tensor powers, their comparison isomorphisms and the
coevaluation of the image pairing written out. -/
theorem coevaluation_aux :
    (ε F ≫ F.map (η_ V V) ≫ δ F V V) ≫ F.obj V ◁ (ρ_ (F.obj V)).inv =
      ε F ≫ F.map (η_ V V ≫ V ◁ (ρ_ V).inv) ≫
        δ F V (V ⊗ 𝟙_ C) ≫ F.obj V ◁ (δ F V (𝟙_ C) ≫ F.obj V ◁ η F) := by
  rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    ← map_rightUnitor_inv_comp_δ_comp_whiskerLeft_η F V]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Monoidal.μ_δ_assoc]

/-- `evaluation_mapTensorPow` with the tensor powers, their comparison isomorphisms and the
evaluation of the image pairing written out. -/
theorem evaluation_aux :
    F.obj V ◁ (ρ_ (F.obj V)).hom ≫ μ F V V ≫ F.map (ε_ V V) ≫ η F =
      (F.obj V ◁ (F.obj V ◁ ε F ≫ μ F V (𝟙_ C)) ≫ μ F V (V ⊗ 𝟙_ C)) ≫
        F.map (V ◁ (ρ_ V).hom ≫ ε_ V V) ≫ η F := by
  rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    ← whiskerLeft_ε_comp_μ_comp_map_rightUnitor_hom F V]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Monoidal.μ_δ_assoc]

/-- The coevaluation of the image of a duality of `V` with itself. -/
theorem coevaluation_mapTensorPow :
    letI := Functor.Monoidal.mapExactPairing F V V
    (η_ (F.obj V) (F.obj V) ≫ F.obj V ◁ (ρ_ (F.obj V)).inv :
      tensorPow (F.obj V) 0 ⟶ tensorPow (F.obj V) 2) =
      F.mapTensorPow V 0 2 (η_ V V ≫ V ◁ (ρ_ V).inv) :=
  coevaluation_aux F V

/-- The evaluation of the image of a duality of `V` with itself. -/
theorem evaluation_mapTensorPow :
    letI := Functor.Monoidal.mapExactPairing F V V
    (F.obj V ◁ (ρ_ (F.obj V)).hom ≫ ε_ (F.obj V) (F.obj V) :
      tensorPow (F.obj V) 2 ⟶ tensorPow (F.obj V) 0) =
      F.mapTensorPow V 2 0 (V ◁ (ρ_ V).hom ≫ ε_ V V) :=
  evaluation_aux F V

end Duality

section Linear

variable (k : Type w) [Semiring k] [Preadditive C] [CategoryTheory.Linear k C] [Preadditive D]
  [CategoryTheory.Linear k D] [F.Additive] [Functor.Linear k F] [F.Full] [F.Faithful]

/-- For a full and faithful linear monoidal functor, the morphisms between two tensor powers of
an object are the morphisms between the tensor powers of its image. -/
noncomputable def mapTensorPowLinearEquiv (n m : ℕ) :
    (tensorPow V n ⟶ tensorPow V m) ≃ₗ[k] (tensorPow (F.obj V) n ⟶ tensorPow (F.obj V) m) where
  toFun := F.mapTensorPow V n m
  invFun g := F.preimage ((F.tensorPowIso V n).inv ≫ g ≫ (F.tensorPowIso V m).hom)
  map_add' f g := by simp [mapTensorPow]
  map_smul' c f := by simp [mapTensorPow, Functor.map_smul]
  left_inv f := by simp [mapTensorPow]
  right_inv g := by simp [mapTensorPow]

/-- The linear equivalence `mapTensorPowLinearEquiv` is `mapTensorPow` on morphisms. -/
theorem mapTensorPowLinearEquiv_apply (n m : ℕ) (f : tensorPow V n ⟶ tensorPow V m) :
    F.mapTensorPowLinearEquiv V k n m f = F.mapTensorPow V n m f := rfl

end Linear

end CategoryTheory.Functor
