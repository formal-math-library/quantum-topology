import Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy

universe v u

open CategoryTheory

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [ModelCategory C]

/-- The *bifibrant replacement functor* `RQ : M ⥤ hMcf` of a model category `M`. It sends `X`
to `RQX`: first the chosen cofibrant replacement `QX ⟶ X` (an acyclic fibration with `QX`
cofibrant), then the chosen fibrant replacement `QX ⟶ RQX` (an acyclic cofibration with
`RQX` fibrant). It sends `f` to the homotopy class of `RQf`, the composite `hR ∘ Q`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.4.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.4.1; Definition 3.4.2; Malkiewich, Spectra and stable homotopy theory, Definition
5.2.17.
Catalogue: ht-def-homotopy-category-4. -/
noncomputable def bifibrantResolution : C ⥤ BifibrantObject.HoCat C :=
  CofibrantObject.HoCat.resolution ⋙ CofibrantObject.HoCat.bifibrantResolution

/-- The *homotopy category* `HoM` of a model category `M`. Its objects are the objects of `M`,
and `HoM(X, Y) = hMcf(RQX, RQY) = π(RQX, RQY)`, the homotopy classes of maps between the
bifibrant replacements, with composition induced by composition in `hMcf`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.4.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.4.1; Definition 3.4.2; Malkiewich, Spectra and stable homotopy theory, Definition
5.2.17.
Catalogue: ht-def-homotopy-category-4. -/
def ModelCategory.HoCat : Type u :=
  InducedCategory _ (bifibrantResolution C).obj

/-- `HoM` is a category: the category structure induced from `hMcf` along `X ↦ RQX`, so
`HoM(X, Y) = hMcf(RQX, RQY)` and composition is composition in `hMcf`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.4.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.4.1; Definition 3.4.2; Malkiewich, Spectra and stable homotopy theory, Definition
5.2.17.
Catalogue: ht-def-homotopy-category-4. -/
noncomputable instance : Category.{v} (ModelCategory.HoCat C) :=
  inferInstanceAs (Category (InducedCategory _ (bifibrantResolution C).obj))

variable {C}

/-- The functor `γ : M ⥤ HoM`. It is the identity on objects and sends a map `f : X ⟶ Y` to
the homotopy class of `RQf : RQX ⟶ RQY`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.4.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.4.1; Definition 3.4.2; Malkiewich, Spectra and stable homotopy theory, Definition
5.2.17.
Catalogue: ht-def-homotopy-category-4. -/
noncomputable def toHoCat : C ⥤ ModelCategory.HoCat C where
  obj X := X
  map f := InducedCategory.homMk ((bifibrantResolution C).map f)
  map_id X := InducedCategory.hom_ext ((bifibrantResolution C).map_id X)
  map_comp f g := InducedCategory.hom_ext ((bifibrantResolution C).map_comp f g)

/-- `γ` is the identity on objects.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.4.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.4.1; Definition 3.4.2; Malkiewich, Spectra and stable homotopy theory, Definition
5.2.17.
Catalogue: ht-def-homotopy-category-4. -/
@[simp]
lemma toHoCat_obj (X : C) : (toHoCat (C := C)).obj X = X := rfl

/-- The class `γ f : γ X ⟶ γ Y` is, as a map of `hMcf`, the class of `RQf : RQX ⟶ RQY`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 14.4.5.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.4.1; Definition 3.4.2; Malkiewich, Spectra and stable homotopy theory, Definition
5.2.17.
Catalogue: ht-def-homotopy-category-4. -/
@[simp]
lemma toHoCat_map_hom {X Y : C} (f : X ⟶ Y) :
    InducedCategory.Hom.hom (toHoCat.map f) = (bifibrantResolution C).map f := rfl

end HomotopicalAlgebra
