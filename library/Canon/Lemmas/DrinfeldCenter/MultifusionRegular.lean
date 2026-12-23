/-
Morphisms of the Drinfeld centre of a multifusion category over an algebraically closed field
of characteristic zero are von Neumann regular.
-/
import Canon.Lemmas.Center.Averaging
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.Ocneanu.Weights

/-!
# Regularity of the Drinfeld centre of a multifusion category

A morphism `f` is von Neumann regular when `f ≫ g ≫ f = f` for some `g`.

Let `C` be a linear monoidal category with averaging data `d` (`TensorCat.Ocneanu.AveragingData`:
a finite frame of split objects with two-sided duals and weights satisfying the link
condition). For objects `X`, `Y` of the Drinfeld centre and a morphism `f` of `C` between
their underlying objects, put

`leftConj X Y f U = e_X(U)⁻¹ ≫ (f ▷ U) ≫ e_Y(U) : U ⊗ X ⟶ U ⊗ Y`

(`TensorCat.DrinfeldCenter.leftConj`), a family natural in `U`, and let
`centerAverage d X Y f` be its weighted partial trace `d.avg`.

* `centerAverage_comm`: the average commutes with the half-braidings, by the sliding lemma
  `TensorCat.Ocneanu.AveragingData.slide`;
* `centerAverage_comp`: it is compatible with composition with morphisms of the centre;
* `centerAverage_map`: on a morphism of the centre it is composition with the natural
  endomorphism `d.zeta`.

A multifusion category over an algebraically closed field of characteristic zero has averaging
data with invertible `zeta` (`TensorCat.Ocneanu.exists_averagingData`), and its morphisms are
regular. Hence:

* `exists_comp_comp_eq_of_isMultifusion`: every morphism of the Drinfeld centre of a
  multifusion category over an algebraically closed field of characteristic zero is regular in
  the centre. The unit object need not be simple.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace TensorCat.DrinfeldCenter

open TensorCat.Ocneanu

section Conj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : DrinfeldCenter C)

/-- The conjugate of a morphism `f` of `C` between the underlying objects of two objects of the
centre by their half-braidings at `U`, on the left: `U ⊗ X ≅ X ⊗ U ⟶ Y ⊗ U ≅ U ⊗ Y`. -/
def leftConj (f : (forget C).obj X ⟶ (forget C).obj Y) (U : C) :
    U ⊗ (forget C).obj X ⟶ U ⊗ (forget C).obj Y :=
  (halfBraiding X U).inv ≫ f ▷ U ≫ (halfBraiding Y U).hom

/-- The left conjugates of `f` are natural in `U`. -/
theorem leftConj_natural (f : (forget C).obj X ⟶ (forget C).obj Y) {U U' : C} (g : U ⟶ U') :
    g ▷ (forget C).obj X ≫ leftConj X Y f U' = leftConj X Y f U ≫ g ▷ (forget C).obj Y := by
  dsimp only [leftConj]
  rw [← Category.assoc, ← CenterAveraging.halfBraiding_inv_naturality, Category.assoc,
    whisker_exchange_assoc, halfBraiding_naturality]
  simp only [Category.assoc]

/-- The left conjugate of the underlying morphism of a morphism of the centre is that morphism,
whiskered. -/
theorem leftConj_map (φ : X ⟶ Y) (U : C) :
    leftConj X Y ((forget C).map φ) U = U ◁ (forget C).map φ := by
  dsimp only [leftConj]
  rw [halfBraiding_comm, Iso.inv_hom_id_assoc]

variable {X Y}

/-- Left conjugation is compatible with composition with morphisms of the centre on both
sides. -/
theorem leftConj_comp {X' Y' : DrinfeldCenter C} (a : X' ⟶ X)
    (f : (forget C).obj X ⟶ (forget C).obj Y) (c : Y ⟶ Y') (U : C) :
    leftConj X' Y' ((forget C).map a ≫ f ≫ (forget C).map c) U =
      U ◁ (forget C).map a ≫ leftConj X Y f U ≫ U ◁ (forget C).map c := by
  have ha : (halfBraiding X' U).inv ≫ (forget C).map a ▷ U =
      U ◁ (forget C).map a ≫ (halfBraiding X U).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, halfBraiding_comm]
  dsimp only [leftConj]
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, halfBraiding_comm,
    reassoc_of% ha]
  simp only [Category.assoc]

variable (X Y)

/-- The left conjugate of `f` at a tensor product `U ⊗ W` is the left conjugate at `U`,
whiskered by `W` and conjugated by the half-braidings at `W`. -/
theorem leftConj_tensor (f : (forget C).obj X ⟶ (forget C).obj Y) (U W : C) :
    (α_ U W ((forget C).obj X)).inv ≫ leftConj X Y f (U ⊗ W) ≫ (α_ U W ((forget C).obj Y)).hom =
      U ◁ (halfBraiding X W).inv ≫ (α_ U ((forget C).obj X) W).inv ≫ leftConj X Y f U ▷ W ≫
        (α_ U ((forget C).obj Y) W).hom ≫ U ◁ (halfBraiding Y W).hom := by
  dsimp only [leftConj]
  rw [halfBraiding_tensor, CenterAveraging.halfBraiding_tensor_inv]
  simp

end Conj

section Average

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (d : AveragingData k C)

/-- The average of a morphism `f` of `C` between the underlying objects of two objects of the
centre with respect to averaging data `d`: the weighted partial trace of the left conjugates
of `f`. -/
def centerAverage (X Y : DrinfeldCenter C) (f : (forget C).obj X ⟶ (forget C).obj Y) :
    (forget C).obj X ⟶ (forget C).obj Y :=
  d.avg (leftConj X Y f)

/-- The average of a morphism commutes with the half-braidings: it is a morphism of the
centre. -/
theorem centerAverage_comm (X Y : DrinfeldCenter C) (f : (forget C).obj X ⟶ (forget C).obj Y)
    (W : C) :
    centerAverage d X Y f ▷ W ≫ (halfBraiding Y W).hom =
      (halfBraiding X W).hom ≫ W ◁ centerAverage d X Y f := by
  have h := d.slide W (leftConj X Y f) (fun g => leftConj_natural X Y f g)
  have h2 : (fun U : C => (α_ U W ((forget C).obj X)).inv ≫ leftConj X Y f (U ⊗ W) ≫
        (α_ U W ((forget C).obj Y)).hom) =
      fun U : C => U ◁ (halfBraiding X W).inv ≫
        (fun U' : C => (fun U'' : C => (α_ U'' ((forget C).obj X) W).inv ≫
          leftConj X Y f U'' ▷ W ≫ (α_ U'' ((forget C).obj Y) W).hom) U' ≫
            U' ◁ (halfBraiding Y W).hom) U := by
    funext U
    rw [leftConj_tensor]
    simp only [Category.assoc]
  rw [h2, d.avg_comp_left, d.avg_comp_right, d.avg_whiskerRight] at h
  dsimp only [centerAverage]
  rw [← h, Iso.hom_inv_id_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The average is compatible with composition with morphisms of the centre on both sides. -/
theorem centerAverage_comp {X Y X' Y' : DrinfeldCenter C} (a : X' ⟶ X)
    (f : (forget C).obj X ⟶ (forget C).obj Y) (c : Y ⟶ Y') :
    centerAverage d X' Y' ((forget C).map a ≫ f ≫ (forget C).map c) =
      (forget C).map a ≫ centerAverage d X Y f ≫ (forget C).map c := by
  have h : leftConj X' Y' ((forget C).map a ≫ f ≫ (forget C).map c) =
      fun U : C => U ◁ (forget C).map a ≫
        (fun U' : C => leftConj X Y f U' ≫ U' ◁ (forget C).map c) U := by
    funext U
    exact leftConj_comp a f c U
  dsimp only [centerAverage]
  rw [h, d.avg_comp_left, d.avg_comp_right]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On the underlying morphism of a morphism of the centre the average is composition with the
natural endomorphism `zeta` of the averaging data. -/
theorem centerAverage_map {X Y : DrinfeldCenter C} (φ : X ⟶ Y) :
    centerAverage d X Y ((forget C).map φ) = (forget C).map φ ≫ d.zeta ((forget C).obj Y) := by
  have h : leftConj X Y ((forget C).map φ) =
      fun U : C => U ◁ (forget C).map φ ≫ (fun U' : C => 𝟙 (U' ⊗ (forget C).obj Y)) U := by
    funext U
    rw [leftConj_map, Category.comp_id]
  dsimp only [centerAverage]
  rw [h, d.avg_comp_left, d.zeta_eq_avg]

/-- Von Neumann regularity passes to the Drinfeld centre along averaging data with invertible
`zeta`: if every morphism `f` of `C` has a `g` with `f ≫ g ≫ f = f`, then so does every
morphism of the Drinfeld centre. -/
theorem exists_comp_comp_eq_of_averagingData (hd : ∀ B : C, IsIso (d.zeta B))
    (hreg : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f)
    {X Y : DrinfeldCenter C} (φ : X ⟶ Y) : ∃ ψ : Y ⟶ X, φ ≫ ψ ≫ φ = φ := by
  obtain ⟨g, hg⟩ := hreg ((forget C).map φ)
  let E : Y ⟶ X := homMk (centerAverage d Y X g) (centerAverage_comm d Y X g)
  let Z : Y ⟶ Y := homMk (d.zeta ((forget C).obj Y)) (fun W => by
    have h := centerAverage_comm d Y Y ((forget C).map (𝟙 Y)) W
    rw [centerAverage_map, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h)
  have hZ : IsIso ((forget C).map Z) := hd _
  have hZ' : IsIso Z := isIso_of_reflects_iso Z (forget C)
  have h1 : φ ≫ E ≫ φ = φ ≫ Z := by
    apply hom_ext
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, forget_map_homMk, forget_map_homMk,
      ← centerAverage_comp, hg, centerAverage_map]
  have h2 : (E ≫ φ) ≫ Z = Z ≫ E ≫ φ := by
    apply hom_ext
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    exact d.zeta_naturality _
  have h3 : inv Z ≫ E ≫ φ = (E ≫ φ) ≫ inv Z := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← h2, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ⟨inv Z ≫ E, ?_⟩
  calc φ ≫ (inv Z ≫ E) ≫ φ = φ ≫ inv Z ≫ E ≫ φ := by rw [Category.assoc]
    _ = (φ ≫ E ≫ φ) ≫ inv Z := by rw [h3, Category.assoc, Category.assoc, Category.assoc]
    _ = φ := by rw [h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end Average

section Multifusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsMultifusion k C]

include k in
/-- **Regularity of the Drinfeld centre of a multifusion category.** Let `C` be a multifusion
category over an algebraically closed field of characteristic zero; the unit object need not
be simple. Then for every morphism `φ` of the Drinfeld centre of `C` there is a morphism `ψ`
of the centre with `φ ≫ ψ ≫ φ = φ`. -/
theorem exists_comp_comp_eq_of_isMultifusion {A B : DrinfeldCenter C} (φ : A ⟶ B) :
    ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  obtain ⟨d, hd⟩ := exists_averagingData k C
  have hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
    obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    exact fun f => exists_comp_comp_eq_of_isSemisimple k f
  exact exists_comp_comp_eq_of_averagingData d hd hreg φ

end Multifusion


end TensorCat.DrinfeldCenter
