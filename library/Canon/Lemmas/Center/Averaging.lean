/-
Averaging morphisms of a finite split semisimple category into its Drinfeld centre.
-/
import Canon.Lemmas.Pivotal.HaarDecomposition
import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.TensorCat.DrinfeldCenter

/-!
# Averaging morphisms into the Drinfeld centre

Let `C` be a linear monoidal category and `s : ι → C` a finite Hom-orthogonal family of non-zero
objects with scalar endomorphisms and two-sided duals `s' i`, containing the unit object, such
that every object is a finite direct sum of members of the family. For objects `X`, `Y` of the
Drinfeld centre and a morphism `f` of `C` between their underlying objects, put

`conj X Y f W = e_X(W) ≫ (W ◁ f) ≫ e_Y(W)⁻¹ : X ⊗ W ⟶ Y ⊗ W`

(`CenterAveraging.conj`) and let `average s s' d X Y f` be the sum over the family of the partial
traces of `conj X Y f (s i)` over `s i`, weighted by the left dimensions `d i`. This is the
conditional expectation of Müger (*From subfactors to categories and topology II*, Lemma 3.10)
up to the factor `dim C`:

* `average_comm`: `average s s' d X Y f` commutes with the half-braidings, by the sliding lemma;
* `average_map`: on a morphism of the centre it is multiplication by `∑ i, d i * d' i`, the sum of
  the products of the left and right dimensions of the members;
* `average_comp`: it is compatible with composition with morphisms of the centre on both sides.

Consequently (`exists_comp_comp_eq`), if that sum of products of dimensions is non-zero and every
morphism `f` of `C` is von Neumann regular (`f ≫ g ≫ f = f` for some `g`), then every morphism
of the Drinfeld centre is von Neumann regular in the centre.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple
open TensorCat TensorCat.DrinfeldCenter

universe v u

noncomputable section

namespace CenterAveraging

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section conj

variable (X Y : DrinfeldCenter C)

/-- The conjugate of a morphism `f` of `C` between the underlying objects of two objects of the
centre by their half-braidings at `W`: `X ⊗ W ≅ W ⊗ X ⟶ W ⊗ Y ≅ Y ⊗ W`. -/
def conj (f : (forget C).obj X ⟶ (forget C).obj Y) (W : C) :
    (forget C).obj X ⊗ W ⟶ (forget C).obj Y ⊗ W :=
  (halfBraiding X W).hom ≫ W ◁ f ≫ (halfBraiding Y W).inv

/-- The inverse half-braiding is natural in its second argument. -/
theorem halfBraiding_inv_naturality {W W' : C} (g : W ⟶ W') :
    (halfBraiding Y W).inv ≫ (forget C).obj Y ◁ g =
      g ▷ (forget C).obj Y ≫ (halfBraiding Y W').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, halfBraiding_naturality]

/-- The conjugates of `f` are natural in `W`. -/
theorem conj_natural (f : (forget C).obj X ⟶ (forget C).obj Y) {W W' : C} (g : W ⟶ W') :
    (forget C).obj X ◁ g ≫ conj X Y f W' = conj X Y f W ≫ (forget C).obj Y ◁ g := by
  dsimp only [conj]
  rw [halfBraiding_naturality_assoc, ← whisker_exchange_assoc, Category.assoc, Category.assoc,
    halfBraiding_inv_naturality]

/-- The conjugate of the underlying morphism of a morphism of the centre is that morphism,
whiskered. -/
theorem conj_map (φ : X ⟶ Y) (W : C) : conj X Y ((forget C).map φ) W = (forget C).map φ ▷ W := by
  dsimp only [conj]
  rw [← halfBraiding_comm_assoc, Iso.hom_inv_id, Category.comp_id]

variable {X Y}

/-- Conjugation is compatible with composition with morphisms of the centre on both sides. -/
theorem conj_comp {X' Y' : DrinfeldCenter C} (a : X' ⟶ X)
    (f : (forget C).obj X ⟶ (forget C).obj Y) (c : Y ⟶ Y') (W : C) :
    conj X' Y' ((forget C).map a ≫ f ≫ (forget C).map c) W =
      (forget C).map a ▷ W ≫ conj X Y f W ≫ (forget C).map c ▷ W := by
  have hc : W ◁ (forget C).map c ≫ (halfBraiding Y' W).inv =
      (halfBraiding Y W).inv ≫ (forget C).map c ▷ W := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, halfBraiding_comm]
  dsimp only [conj]
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, hc, ← halfBraiding_comm_assoc]
  simp only [Category.assoc]

variable (X Y)

/-- The inverse half-braiding at a tensor product. -/
theorem halfBraiding_tensor_inv (U W : C) :
    (halfBraiding Y (U ⊗ W)).inv =
      (α_ U W ((forget C).obj Y)).hom ≫ U ◁ (halfBraiding Y W).inv ≫
        (α_ U ((forget C).obj Y) W).inv ≫ (halfBraiding Y U).inv ▷ W ≫
        (α_ ((forget C).obj Y) U W).hom := by
  apply Iso.inv_ext
  rw [halfBraiding_tensor]
  simp

/-- The conjugate of `f` at a tensor product `U ⊗ W` is the conjugate at `W`, whiskered by `U`
and conjugated by the half-braidings at `U`. -/
theorem conj_tensor (f : (forget C).obj X ⟶ (forget C).obj Y) (U W : C) :
    (α_ ((forget C).obj X) U W).hom ≫ conj X Y f (U ⊗ W) ≫ (α_ ((forget C).obj Y) U W).inv =
      (halfBraiding X U).hom ▷ W ≫ (α_ U ((forget C).obj X) W).hom ≫ U ◁ conj X Y f W ≫
        (α_ U ((forget C).obj Y) W).inv ≫ (halfBraiding Y U).inv ▷ W := by
  dsimp only [conj]
  rw [halfBraiding_tensor, halfBraiding_tensor_inv]
  simp

end conj

section average

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]
variable {ι : Type*} [Fintype ι] (s s' : ι → C) [∀ i, ExactPairing (s i) (s' i)]
  [∀ i, ExactPairing (s' i) (s i)] (d : ι → k)

/-- The average of a morphism `f` of `C` between the underlying objects of two objects of the
centre: the sum over the family `s` of the partial traces over `s i` of the conjugates
`conj X Y f (s i)`, weighted by the scalars `d i`. -/
def average (X Y : DrinfeldCenter C) (f : (forget C).obj X ⟶ (forget C).obj Y) :
    (forget C).obj X ⟶ (forget C).obj Y :=
  ∑ i, d i • Pivotal.rightPartialTrace (s i) (s' i) (conj X Y f (s i))

/-- The average of a morphism commutes with the half-braidings: it is a morphism of the centre.
Here `s` is a finite Hom-orthogonal family of non-zero objects with scalar endomorphisms and
two-sided duals, containing the unit object up to isomorphism, over which every object
decomposes, and `d i` is the left dimension of `s i`. -/
theorem average_comm (hd : ∀ i, Pivotal.leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _)
    (o : HomOrthogonal s) (hend : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 _)
    (h0 : ∀ i, 𝟙 (s i) ≠ 0) (hu : ∃ u, Nonempty (s u ≅ 𝟙_ C))
    (hdec : ∀ Z : C, Nonempty (Decomposition s Z))
    (X Y : DrinfeldCenter C) (f : (forget C).obj X ⟶ (forget C).obj Y) (U : C) :
    average s s' d X Y f ▷ U ≫ (halfBraiding Y U).hom =
      (halfBraiding X U).hom ≫ U ◁ average s s' d X Y f := by
  have h := Pivotal.sum_rightPartialTrace_natural_of_decomposition s s' d hd o hend h0 hu
    (fun _ => hdec _) (fun _ => hdec _) U (fun _ => hdec _) (fun _ => hdec _) ((forget C).obj X)
    (conj X Y f) (fun g => conj_natural X Y f g)
  have h2 : ∀ j, Pivotal.rightPartialTrace (s j) (s' j)
      ((α_ ((forget C).obj X) U (s j)).hom ≫ conj X Y f (U ⊗ s j) ≫
        (α_ ((forget C).obj Y) U (s j)).inv) =
      (halfBraiding X U).hom ≫ U ◁ Pivotal.rightPartialTrace (s j) (s' j) (conj X Y f (s j)) ≫
        (halfBraiding Y U).inv := by
    intro j
    have e : (α_ U ((forget C).obj X) (s j)).hom ≫ U ◁ conj X Y f (s j) ≫
        (α_ U ((forget C).obj Y) (s j)).inv ≫ (halfBraiding Y U).inv ▷ s j =
        ((α_ U ((forget C).obj X) (s j)).hom ≫ U ◁ conj X Y f (s j) ≫
          (α_ U ((forget C).obj Y) (s j)).inv) ≫ (halfBraiding Y U).inv ▷ s j := by
      simp only [Category.assoc]
    rw [conj_tensor, Pivotal.rightPartialTrace_comp_left, e, Pivotal.rightPartialTrace_comp_right,
      Pivotal.rightPartialTrace_whiskerLeft]
  have h3 : (halfBraiding X U).hom ≫ U ◁ average s s' d X Y f ≫ (halfBraiding Y U).inv =
      average s s' d X Y f ▷ U := by
    dsimp only [average]
    rw [← h]
    simp only [h2, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp,
      Linear.comp_smul, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul]
  rw [← h3]
  simp

/-- On the underlying morphism of a morphism of the centre the average is multiplication by
`∑ i, d i * d' i`, where `d' i` is the right dimension of `s i`. -/
theorem average_map (d' : ι → k)
    (hd' : ∀ i, Pivotal.rightTrace (s i) (s' i) (𝟙 _) = d' i • 𝟙 _) {X Y : DrinfeldCenter C}
    (φ : X ⟶ Y) :
    average s s' d X Y ((forget C).map φ) = (∑ i, d i * d' i) • (forget C).map φ := by
  dsimp only [average]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conj_map, ← Category.comp_id ((forget C).map φ ▷ s i), Pivotal.rightPartialTrace_comp_left,
    Pivotal.rightPartialTrace_id, hd' i, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id, smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The average is compatible with composition with morphisms of the centre on both sides. -/
theorem average_comp {X Y X' Y' : DrinfeldCenter C} (a : X' ⟶ X)
    (f : (forget C).obj X ⟶ (forget C).obj Y) (c : Y ⟶ Y') :
    average s s' d X' Y' ((forget C).map a ≫ f ≫ (forget C).map c) =
      (forget C).map a ≫ average s s' d X Y f ≫ (forget C).map c := by
  dsimp only [average]
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conj_comp, Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right,
    Linear.smul_comp, Linear.comp_smul]

/-- Von Neumann regularity passes to the Drinfeld centre. Let `s` be a finite Hom-orthogonal
family of non-zero objects with scalar endomorphisms and two-sided duals, containing the unit
object up to isomorphism, over which every object decomposes; let `d i` and `d' i` be the left
and right dimensions of `s i` and suppose `∑ i, d i * d' i ≠ 0`. If every morphism `f` of `C`
has a `g` with `f ≫ g ≫ f = f`, then so does every morphism of the Drinfeld centre. -/
theorem exists_comp_comp_eq (hd : ∀ i, Pivotal.leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _)
    (o : HomOrthogonal s) (hend : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 _)
    (h0 : ∀ i, 𝟙 (s i) ≠ 0) (hu : ∃ u, Nonempty (s u ≅ 𝟙_ C))
    (hdec : ∀ Z : C, Nonempty (Decomposition s Z)) (d' : ι → k)
    (hd' : ∀ i, Pivotal.rightTrace (s i) (s' i) (𝟙 _) = d' i • 𝟙 _)
    (hdim : ∑ i, d i * d' i ≠ 0)
    (hreg : ∀ {A B : C} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f)
    {X Y : DrinfeldCenter C} (φ : X ⟶ Y) : ∃ ψ : Y ⟶ X, φ ≫ ψ ≫ φ = φ := by
  obtain ⟨g, hg⟩ := hreg ((forget C).map φ)
  refine ⟨(∑ i, d i * d' i)⁻¹ • homMk (average s s' d Y X g)
    (average_comm s s' d hd o hend h0 hu hdec Y X g), hom_ext ?_⟩
  rw [Functor.map_comp, Functor.map_comp, forget_map_smul, forget_map_homMk, Linear.smul_comp,
    Linear.comp_smul, ← average_comp, hg, average_map s s' d d' hd', smul_smul,
    inv_mul_cancel₀ hdim, one_smul]

end average

end CenterAveraging
