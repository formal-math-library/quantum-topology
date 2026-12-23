import Canon.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionGradedLineExtension
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionLineExtension
import Canon.Lemmas.CategoryTheory.Linear.DayTensor.Extension

/-!
# Tests for the Day convolution extension

* An example: over the linear category with one object whose endomorphisms are the scalars, the
  linear presheaves are the modules, and the tensor product of modules with the exchange of
  factors is the Day convolution extension; the direct sum of modules is a symmetric monoidal
  structure that is not one.
* An example whose braiding is not symmetric: over the graded lines, the linear category whose
  objects are the integers, with the scalars as endomorphisms of every object, no other non-zero
  morphisms, and the scalar `q ^ (a * b)` as braiding of the objects `a` and `b`, the linear
  presheaves are the graded modules, and the tensor product of graded modules with the exchange
  of factors multiplied by `q ^ (i * j)` in degrees `i` and `j` is the Day convolution extension.
  For `q * q ≠ 1` the braiding of the graded lines is not symmetric, and the same tensor product
  with the inverse braiding, taken the other way round, is not the Day convolution extension.
* Existence: every small linear braided category has a Day convolution extension, so the
  condition is met in the whole setting of the source.
* The tensor product is a Day convolution: for every two linear presheaves `F` and `G` there is a
  Day convolution of them, in the sense of `CategoryTheory.Linear.DayConvolution`, whose
  presheaf is `F ⊗ G`.
* Values on representable presheaves: the tensor product of the presheaves represented by `X`
  and `Y` is represented by `X ⊗ Y`, the unit is represented by the unit, every Day convolution
  of two representable presheaves is representable, and the associator and the braiding of
  representable presheaves are the images of those of `A`.
* The extension is unique: two braided monoidal structures on the linear presheaves that are
  Day convolution extensions have isomorphic tensor products of every two presheaves.
-/

namespace CategoryTheory

namespace Linear

namespace IsDayConvolutionExtension

open MonoidalCategory Limits Opposite

universe w

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]

section Values

variable [MonoidalCategory (LeftModule k A)] [BraidedCategory (LeftModule k A)]

/-- For a Day convolution extension, the tensor product of two linear presheaves is their Day
convolution: some Day convolution of `F` and `G` has the presheaf `F ⊗ G`. -/
theorem exists_dayConvolution_obj_eq (h : IsDayConvolutionExtension k A)
    (F G : LeftModule k A) : ∃ d : DayConvolution k F G, d.obj = F ⊗ G := by
  obtain ⟨-, -, -, η, -, hη, -⟩ := h.isExtension
  obtain ⟨d, e, -⟩ := hη F G
  exact ⟨d.ofIso e, rfl⟩

/-- For a Day convolution extension, the tensor product of the presheaves represented by `X` and
by `Y` is the presheaf represented by `X ⊗ Y`. -/
theorem nonempty_tensor_yoneda_iso (h : IsDayConvolutionExtension k A) (X Y : A) :
    Nonempty ((yonedaModule k A).obj X ⊗ (yonedaModule k A).obj Y ≅
      (yonedaModule k A).obj (X ⊗ Y)) := by
  have := h.isExtension.1.some
  exact ⟨Functor.Monoidal.μIso (yonedaModule k A) X Y⟩

/-- For a Day convolution extension, the unit of the linear presheaves is the presheaf
represented by the unit of `A`. -/
theorem nonempty_unit_iso (h : IsDayConvolutionExtension k A) :
    Nonempty (𝟙_ (LeftModule k A) ≅ (yonedaModule k A).obj (𝟙_ A)) := by
  have := h.isExtension.1.some
  exact ⟨Functor.Monoidal.εIso (yonedaModule k A)⟩

/-- For a Day convolution extension, the Day convolution of two representable presheaves is
representable: every Day convolution of the presheaves represented by `X` and by `Y` is
isomorphic to the presheaf represented by `X ⊗ Y`. -/
theorem dayConvolution_yoneda (h : IsDayConvolutionExtension k A) (X Y : A)
    (d : DayConvolution k ((yonedaModule k A).obj X) ((yonedaModule k A).obj Y)) :
    Nonempty (d.obj ≅ (yonedaModule k A).obj (X ⊗ Y)) := by
  obtain ⟨d', hd'⟩ := exists_dayConvolution_obj_eq h ((yonedaModule k A).obj X)
    ((yonedaModule k A).obj Y)
  obtain ⟨e⟩ := nonempty_tensor_yoneda_iso h X Y
  exact ⟨d.iso d' ≪≫ eqToIso hd' ≪≫ e⟩

/-- For a Day convolution extension, the associator of three representable presheaves is the
image of the associator of `A`, through isomorphisms of the tensor products of representable
presheaves with the presheaves represented by the tensor products. -/
theorem map_associator (h : IsDayConvolutionExtension k A) :
    ∃ μ : ∀ X Y : A, (yonedaModule k A).obj X ⊗ (yonedaModule k A).obj Y ≅
        (yonedaModule k A).obj (X ⊗ Y),
      ∀ X Y Z : A, (μ X Y).hom ▷ (yonedaModule k A).obj Z ≫ (μ (X ⊗ Y) Z).hom ≫
          (yonedaModule k A).map (α_ X Y Z).hom =
        (α_ ((yonedaModule k A).obj X) ((yonedaModule k A).obj Y)
            ((yonedaModule k A).obj Z)).hom ≫
          (yonedaModule k A).obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom := by
  have := h.isExtension.1.some
  exact ⟨fun X Y => Functor.Monoidal.μIso (yonedaModule k A) X Y,
    fun X Y Z => Functor.LaxMonoidal.associativity (yonedaModule k A) X Y Z⟩

/-- For a Day convolution extension, the braiding of two representable presheaves is the image
of the braiding of `A`, through isomorphisms of the tensor products of representable presheaves
with the presheaves represented by the tensor products. -/
theorem map_braiding (h : IsDayConvolutionExtension k A) :
    ∃ μ : ∀ X Y : A, (yonedaModule k A).obj X ⊗ (yonedaModule k A).obj Y ≅
        (yonedaModule k A).obj (X ⊗ Y),
      ∀ X Y : A, (μ X Y).hom ≫ (yonedaModule k A).map (β_ X Y).hom =
        (β_ ((yonedaModule k A).obj X) ((yonedaModule k A).obj Y)).hom ≫ (μ Y X).hom := by
  have := h.isExtension.1.some
  exact ⟨fun X Y => Functor.Monoidal.μIso (yonedaModule k A) X Y,
    fun X Y => Functor.Braided.braided X Y⟩

end Values

variable (k A) in
/-- The structure exists for every small linear braided category: Day convolution makes the
linear presheaves a braided monoidal category that is the extension of the structure of `A`. -/
theorem exists_monoidalCategory :
    ∃ (_ : MonoidalCategory (LeftModule k A)) (_ : BraidedCategory (LeftModule k A)),
      IsDayConvolutionExtension k A :=
  ⟨DayTensor.monoidal k A, DayTensor.braided k A, DayTensor.isDayConvolutionExtension k⟩

/-- The extension is unique on objects: for two braided monoidal structures on the linear
presheaves on `A` that are Day convolution extensions, the two tensor products of every two
presheaves are isomorphic. -/
theorem nonempty_tensorObj_iso (m₁ m₂ : MonoidalCategory (LeftModule k A))
    (b₁ : @BraidedCategory (LeftModule k A) _ m₁) (b₂ : @BraidedCategory (LeftModule k A) _ m₂)
    (h₁ : @IsDayConvolutionExtension k _ A _ _ _ _ _ _ _ m₁ b₁)
    (h₂ : @IsDayConvolutionExtension k _ A _ _ _ _ _ _ _ m₂ b₂) (F G : LeftModule k A) :
    Nonempty (@tensorObj _ _ m₁.toMonoidalCategoryStruct F G ≅
      @tensorObj _ _ m₂.toMonoidalCategoryStruct F G) := by
  obtain ⟨d₁, e₁⟩ := @exists_dayConvolution_obj_eq k _ A _ _ _ _ _ _ _ m₁ b₁ h₁ F G
  obtain ⟨d₂, e₂⟩ := @exists_dayConvolution_obj_eq k _ A _ _ _ _ _ _ _ m₂ b₂ h₂ F G
  exact ⟨eqToIso e₁.symm ≪≫ d₁.iso d₂ ≪≫ eqToIso e₂⟩

/-! ### The category with one object -/

section Line

variable {k : Type w} [CommRing k]

/-- An example. Over the linear category with one object whose endomorphisms are the scalars,
the linear presheaves are the `k`-modules, and the tensor product of modules with the exchange
of factors is the Day convolution extension of the structure of that category: the value of the
tensor product of two presheaves is the tensor product of their values, and the value of the
unit is `k`. -/
theorem line_isDayConvolutionExtension :
    IsDayConvolutionExtension k (Line k) ∧
      (∀ (F G : LeftModule k (Line k)) (X : (Line k)ᵒᵖ),
        (F ⊗ G).obj.obj X = F.obj.obj (op Line.pt) ⊗ G.obj.obj (op Line.pt)) ∧
      ∀ X : (Line k)ᵒᵖ, (𝟙_ (LeftModule k (Line k))).obj.obj X = 𝟙_ (ModuleCat.{w} k) :=
  ⟨Line.isDayConvolutionExtension, Line.tensorObj_obj_obj k, Line.tensorUnit_obj_obj k⟩

/-- Not every symmetric monoidal structure on the presheaves is the Day convolution extension:
over the category with one object and a non-zero ring, the direct sum of modules, with the zero
module as unit and the exchange of summands as braiding, is not one. -/
theorem line_not_isDayConvolutionExtension_coprod [Nontrivial k] :
    ¬ @IsDayConvolutionExtension k _ (Line k) _ _ _ _ _ _ _
      (monoidalOfHasFiniteCoproducts (LeftModule k (Line k)))
      (symmetricOfHasFiniteCoproducts (LeftModule k (Line k))).toBraidedCategory :=
  Line.not_isDayConvolutionExtension_coprod

end Line

section GradedLine

/-- An example whose braiding is not symmetric. The graded lines are the `k`-linear category
whose objects are the integers, in which the endomorphisms of every object are the scalars and
the morphisms between different objects are zero; the tensor product adds the degrees, and the
braiding of the objects `a` and `b` is the scalar `q ^ (a * b)`, for a unit `q`. Their linear
presheaves are the graded modules, and the tensor product of graded modules, with the exchange
of factors multiplied by `q ^ (i * j)` in degrees `i` and `j` as braiding, is the Day convolution
extension of the structure of the graded lines. The
value of the tensor product of two presheaves in degree `n` receives the tensor products of
their values in the degrees `i` and `j` with `i + j = n`, and the braiding is on them the
exchange of the factors multiplied by `q ^ (i * j)`. The braiding of the graded lines is
symmetric only when `q * q = 1`: the braiding of the object `1` with itself, applied twice, is
the identity exactly then. -/
theorem gradedLine_isDayConvolutionExtension (q : kˣ) :
    IsDayConvolutionExtension k (GradedLine q) ∧
      (∀ (F G : LeftModule k (GradedLine q)) (i j n : ℤ) (h : i + j = n),
        GradedObject.Monoidal.ιTensorObj ((GradedLine.ev q).obj F) ((GradedLine.ev q).obj G)
            i j n h ≫ (β_ F G).hom.hom.app (op ⟨n⟩) =
          ((q ^ (i * j) : kˣ) : k) • ((β_ (F.obj.obj (op ⟨i⟩)) (G.obj.obj (op ⟨j⟩))).hom ≫
            GradedObject.Monoidal.ιTensorObj ((GradedLine.ev q).obj G) ((GradedLine.ev q).obj F)
              j i n (by rw [add_comm]; exact h))) ∧
      ((β_ (⟨1⟩ : GradedLine q) ⟨1⟩).hom ≫ (β_ (⟨1⟩ : GradedLine q) ⟨1⟩).hom = 𝟙 _ ↔
        q * q = 1) :=
  ⟨GradedLine.isDayConvolutionExtension q,
    fun F G i j n h => GradedModule.ι_braiding_hom q ((GradedLine.ev q).obj F)
      ((GradedLine.ev q).obj G) i j n h,
    GradedLine.braiding_comp_braiding_eq_id_iff⟩

/-- The condition that the tensor product of graded modules with the reverse braiding, the
inverse of the twisted exchange taken the other way round, is the Day convolution extension of
the structure of the graded lines. -/
def GradedLineReverseExtension (q : kˣ) : Prop :=
  @IsDayConvolutionExtension k _ (GradedLine q) _ _ _ _ _ _ _ _
    (reverseBraiding (LeftModule k (GradedLine q)))

/-- The direction of the braiding matters. Over the graded lines with `q * q ≠ 1`, the tensor
product of graded modules with the reverse braiding is a braided monoidal structure on the
presheaves that is not the Day convolution extension. -/
theorem gradedLine_not_isDayConvolutionExtension_reverseBraiding {q : kˣ} (hq : q * q ≠ 1) :
    ¬ GradedLineReverseExtension q :=
  GradedLine.not_isDayConvolutionExtension_reverseBraiding hq

end GradedLine

end IsDayConvolutionExtension

end Linear

end CategoryTheory
