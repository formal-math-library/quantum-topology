import Canon.CategoryTheory.Monoidal.Fusion.OverSymmetric.FusionCatOver

universe w v u v₁ u₁ v₂ u₂

namespace CategoryTheory

open MonoidalCategory

/-- A Müger centralizer is closed under `⊗` and contains the unit: if `X₁` and `X₂` centralize
every object of `P`, so does `X₁ ⊗ X₂` (hexagon identities), and so does `𝟙`.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Section 3.1, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem BraidedCategory.centralizer_isMonoidal {C : Type u₂} [Category.{v₂} C]
    [MonoidalCategory C] [BraidedCategory C] (P : ObjectProperty C) :
    (BraidedCategory.centralizer P).IsMonoidal where
  prop_unit := fun Y _ => by
    simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
  prop_tensor := fun X₁ X₂ h₁ h₂ Y hY => by
    have e₁ := h₁ hY
    have e₂ := h₂ hY
    rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, e₂, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, e₁,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

namespace FusionCatOver

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  [RigidCategory E] [IsFusionCategory k E] [SymmetricCategory E]

/-- The `/E`-centre `Z_{/E}(A) := E′|_{Z(A)}` of a fusion category `A` over `E`, as a property
of objects of the Drinfeld centre `Z(A)`: the objects `x` of `Z(A)` that centralize every
`T(y)`, `y ∈ E` (the library's `BraidedCategory.centralizer` of the image of `T`, for Mathlib's
default braiding on `Center A`).

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27; the Müger centralizer,
  Section 3.1, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
def centerOver (A : FusionCatOver.{w, v, u, v₁, u₁} k E) : ObjectProperty (Center A.carrier) :=
  BraidedCategory.centralizer fun Z => ∃ X, A.T.toFunctor.obj X = Z

/-- The image of `T` and its essential image have the same centralizer: `centerOver` is the same
whether the centralizer condition is taken over the image or over the essential image of `T`
(a centralizer only sees objects up to isomorphism, by naturality of the braiding).

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27; Section 3.1, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
theorem centerOver_iff_essImage (A : FusionCatOver.{w, v, u, v₁, u₁} k E)
    (Z : Center A.carrier) :
    A.centerOver Z ↔ BraidedCategory.centralizer A.T.toFunctor.essImage Z := by
  constructor
  · rintro h Y ⟨X, ⟨e⟩⟩
    have hX : (β_ (A.T.toFunctor.obj X) Z).hom ≫ (β_ Z (A.T.toFunctor.obj X)).hom = 𝟙 _ :=
      h ⟨X, rfl⟩
    calc (β_ Y Z).hom ≫ (β_ Z Y).hom
        = e.inv ▷ Z ≫ ((β_ (A.T.toFunctor.obj X) Z).hom ≫ (β_ Z (A.T.toFunctor.obj X)).hom) ≫
            e.hom ▷ Z := by simp
      _ = 𝟙 _ := by rw [hX]; simp
  · rintro h _ ⟨X, rfl⟩
    exact h (A.T.toFunctor.obj_mem_essImage X)

/-- The `/E`-centre is closed under `⊗` and contains the unit of `Z(A)`.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27; Section 3.1, pdf p. 8.
Catalogue: qt-def-super-witt-group. -/
instance centerOver_isMonoidal (A : FusionCatOver.{w, v, u, v₁, u₁} k E) :
    A.centerOver.IsMonoidal :=
  BraidedCategory.centralizer_isMonoidal _

/-- The `/E`-centre `Z_{/E}(A)` as a category: the full subcategory of `Z(A)` on
`centerOver A`, with the monoidal structure and the braiding of `Z(A)` (Mathlib's instances on
a full subcategory closed under `⊗`).

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
abbrev CenterOver (A : FusionCatOver.{w, v, u, v₁, u₁} k E) : Type (max u v) :=
  A.centerOver.FullSubcategory

/-- Each `T X` lies in the `/E`-centre: `T X` and `T Y` centralize each other in `Z(A)`, because
`T` is braided and `E` is symmetric (`c_{Y,X} ∘ c_{X,Y} = id` in `E`).

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem T_obj_mem_centerOver (A : FusionCatOver.{w, v, u, v₁, u₁} k E) (X : E) :
    A.centerOver (A.T.toFunctor.obj X) := by
  let _ : A.T.toFunctor.Monoidal := A.T.braided.toMonoidal
  have hb : ∀ X Y : E, Functor.LaxMonoidal.μ A.T.toFunctor X Y ≫ A.T.toFunctor.map (β_ X Y).hom =
      (β_ (A.T.toFunctor.obj Y) (A.T.toFunctor.obj X)).inv ≫
        Functor.LaxMonoidal.μ A.T.toFunctor Y X := by
    intro X Y
    let _ : BraidedCategory (Center A.carrier) := reverseBraiding _
    let _ := A.T.braided
    exact Functor.LaxBraided.braided X Y
  rintro _ ⟨Y, rfl⟩
  have h3 : (β_ (A.T.toFunctor.obj X) (A.T.toFunctor.obj Y)).inv ≫
      (β_ (A.T.toFunctor.obj Y) (A.T.toFunctor.obj X)).inv = 𝟙 _ := by
    rw [← cancel_mono (Functor.LaxMonoidal.μ A.T.toFunctor Y X), Category.assoc, ← hb X Y,
      ← reassoc_of% (hb Y X), ← Functor.map_comp, SymmetricCategory.symmetry,
      Functor.map_id, Category.comp_id, Category.id_comp]
  rw [Iso.comp_inv_eq_id] at h3
  rw [← h3, Iso.inv_hom_id]

/-- The embedding of `E` into the `/E`-centre: `T` with its values in `Z_{/E}(A)`. `Z_{/E}(A)′ = E` is not given.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27; the embedding into the
  Müger centre of a BFC_{/E}, Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
def centerOverη (A : FusionCatOver.{w, v, u, v₁, u₁} k E) : E ⥤ A.CenterOver :=
  A.centerOver.lift A.T.toFunctor A.T_obj_mem_centerOver

/-- The embedding of `E` lands in the Müger centre of `Z_{/E}(A)`: every `T X` is transparent
in `Z_{/E}(A)`, since each object of `Z_{/E}(A)` centralizes `T X` by definition.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
theorem isTransparent_centerOverη_obj (A : FusionCatOver.{w, v, u, v₁, u₁} k E) (X : E) :
    BraidedCategory.IsTransparent (A.centerOverη.obj X) := fun Y =>
  ObjectProperty.hom_ext _ (Y.property ⟨X, rfl⟩)

/-- For a symmetric `E`, the embedding `T`, braided for the braiding of DGNO on `Z(A)`, with the
same tensor structure also satisfies the braiding equation for Mathlib's default braiding on
`Center A` (the inverse one): `μ ≫ T(c_{X,Y}) = c_{T X, T Y} ≫ μ`.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.10, pdf p. 27.
Catalogue: qt-def-super-witt-group. -/
theorem T_braided_default (A : FusionCatOver.{w, v, u, v₁, u₁} k E) (X Y : E) :
    letI : A.T.toFunctor.Monoidal := A.T.braided.toMonoidal
    Functor.LaxMonoidal.μ A.T.toFunctor X Y ≫ A.T.toFunctor.map (β_ X Y).hom =
      (β_ (A.T.toFunctor.obj X) (A.T.toFunctor.obj Y)).hom ≫
        Functor.LaxMonoidal.μ A.T.toFunctor Y X := by
  let _ : A.T.toFunctor.Monoidal := A.T.braided.toMonoidal
  have h : Functor.LaxMonoidal.μ A.T.toFunctor Y X ≫ A.T.toFunctor.map (β_ Y X).hom =
      (β_ (A.T.toFunctor.obj X) (A.T.toFunctor.obj Y)).inv ≫
        Functor.LaxMonoidal.μ A.T.toFunctor X Y := by
    let _ : BraidedCategory (Center A.carrier) := reverseBraiding _
    let _ := A.T.braided
    exact Functor.LaxBraided.braided Y X
  rw [← Iso.inv_ext (SymmetricCategory.symmetry X Y)] at h
  have h2 := congrArg (fun g => (β_ (A.T.toFunctor.obj X) (A.T.toFunctor.obj Y)).hom ≫ g ≫
    A.T.toFunctor.map (β_ X Y).hom) h
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Iso.hom_inv_id_assoc] at h2
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h2
  exact h2.symm

/-- The tensor structure of the embedding `E ⥤ Z_{/E}(A)`: the one of `T`
(`εIso`, `μIso` of `T`, read in the full subcategory).

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
noncomputable def centerOverηCoreMonoidal (A : FusionCatOver.{w, v, u, v₁, u₁} k E) :
    A.centerOverη.CoreMonoidal :=
  let _ : A.T.toFunctor.Monoidal := A.T.braided.toMonoidal
  { εIso := A.centerOver.isoMk (Functor.Monoidal.εIso A.T.toFunctor)
    μIso := fun X Y => A.centerOver.isoMk (Functor.Monoidal.μIso A.T.toFunctor X Y)
    μIso_hom_natural_left := fun f X' => by
      apply ObjectProperty.hom_ext
      exact Functor.LaxMonoidal.μ_natural_left A.T.toFunctor f X'
    μIso_hom_natural_right := fun X' f => by
      apply ObjectProperty.hom_ext
      exact Functor.LaxMonoidal.μ_natural_right A.T.toFunctor X' f
    associativity := fun X Y Z => by
      apply ObjectProperty.hom_ext
      exact Functor.LaxMonoidal.associativity A.T.toFunctor X Y Z
    left_unitality := fun X => by
      apply ObjectProperty.hom_ext
      exact Functor.LaxMonoidal.left_unitality A.T.toFunctor X
    right_unitality := fun X => by
      apply ObjectProperty.hom_ext
      exact Functor.LaxMonoidal.right_unitality A.T.toFunctor X }

/-- The embedding `E ⥤ Z_{/E}(A)` is braided, for the braiding that `Z_{/E}(A)` takes from
`Z(A)` (Mathlib's default on `Center A`), with the tensor structure of `T`
(`T_braided_default`: for a symmetric `E` the convention does not matter).
`Z_{/E}(A)` is not shown fusion,
so this is not yet `Z_{/E}(A)` as a `BraidedFusionCatOver k E`.

See more: Lan, Kong, Wen, Modular extensions of unitary braided fusion categories and 2+1D
  topological/SPT orders with symmetries, Definition 5.11, pdf p. 27; Definition 3.10, pdf p. 12.
Catalogue: qt-def-super-witt-group. -/
@[instance_reducible]
noncomputable def centerOverηBraided (A : FusionCatOver.{w, v, u, v₁, u₁} k E) :
    A.centerOverη.Braided :=
  { A.centerOverηCoreMonoidal.toMonoidal with
    braided := fun X Y => by
      apply ObjectProperty.hom_ext
      exact A.T_braided_default X Y }

end FusionCatOver

end CategoryTheory
