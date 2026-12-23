/-
The generators of `coev ⊠ id` are linear over the generators of the triple product
`Cᴹᵒᵖ ⊠ (C ⊠ Cᴹᵒᵖ)`.
-/
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.UnitSectionMonoidal
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagMirrorGenerators

/-!
# The first factor of the second zigzag on generators

Let `C` be a tensor category, `E'` a product `Cᴹᵒᵖ ⊠ C`, `W` a triple product
presented both as `Cᴹᵒᵖ ⊠ (C ⊠ Cᴹᵒᵖ)` and as `E' ⊠ Cᴹᵒᵖ`, and `I` a product `coev ⊠ id` of
the coevaluation and the identity bimodule category of the monoidal opposite of `C`, a
bimodule category from `Cᴹᵒᵖ`, presented as `Vect ⊠ Cᴹᵒᵖ`, to `W`. The generators `y ⊠ z` of
`I` form a functor `C × Cᴹᵒᵖ ⥤ I` (`BraidedDualizability.TensDual.zigzagMirrorSource`).

* `BraidedDualizability.TensDual.exists_linearOver_zigzagMirrorSource`: this functor commutes with
  the left action `d ⊙ₗ (y, z) = (y, d ⊗ z)` of `Cᴹᵒᵖ`, and with the right action
  `(y, z) ⊙ᵣ (d₁, c, d₂) = ((d₁ ⊗ y) ⊗ c, z ⊗ d₂)` of the second zigzag through the
  generators `d₁ ⊠ (c ⊠ d₂)` of `W`, by compatible isomorphisms.

The right structure is the composite of three comparisons: of the two-sided action on `C`
with the action of `E'` on the coevaluation
(`BraidedDualizability.TensDual.mirrorCoevaluationRightLinearOver`), of the external
product with the componentwise actions, and of the two presentations of `W`. The left
structure is the composite of the unit isomorphism of the action of vector spaces on the
coevaluation (`BraidedDualizability.TensDual.mirrorCoevaluationLeftLinearOver`), of the
external product, and of the unit constraint `k ⊠ d ≅ d`.

The statement for the first zigzag is
`BraidedDualizability.TensDual.exists_linearOver_zigzagSource`.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory MonoidalOpposite PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable {k : Type u} [Field k] {C E E' W : TensCat k}
  {P : TensCat.Product C (mop C) E} {P' : TensCat.Product (mop C) C E'}
  {T : TensCat.Product (mop C) E W}
  {T' : TensCat.Product E' (mop C) W}
  {U' : TensCat.Product (BrTensCat.vect k).toTensCat (mop C) (mop C)} {I : BimodCatB (mop C) W}

attribute [local instance] zigzagMirrorRightAction zigzagMirrorOuterLeftAction
  zigzagMirrorRightBimodule

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory sectRUnitMonoidal

/-- The functor `(d₁, c, d₂) ↦ (d₁ ⊠ c, d₂)` from `Cᴹᵒᵖ × (C × Cᴹᵒᵖ)` to `E' × Cᴹᵒᵖ`, for a
presentation of `E'` as the product `Cᴹᵒᵖ ⊠ C`. -/
def zigzagMirrorBracketing (P' : TensCat.Product (mop C) C E') :
    (mop C).carrier × (C.carrier × (mop C).carrier) ⥤ E'.carrier × (mop C).carrier :=
  prod.inverseAssociator (mop C).carrier C.carrier (mop C).carrier ⋙
    P'.functor.prod (𝟭 (mop C).carrier)

/-- The functor `(d₁, c, d₂) ↦ (d₁ ⊠ c, d₂)` is monoidal: its tensorator is that of the
presentation of `E'` in the first component and the identity in the second. -/
instance (P' : TensCat.Product (mop C) C E') : (zigzagMirrorBracketing P').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso P'.functor).prod (Iso.refl (𝟙_ (mop C).carrier))
      μIso := fun ξ ξ' => (Functor.Monoidal.μIso P'.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1)).prod
        (Iso.refl (ξ.2.2 ⊗ ξ'.2.2))
      μIso_hom_natural_left := fun f ξ' => Prod.ext
        (μ_natural_left (F := P'.functor) (Prod.mkHom f.1 f.2.1) (ξ'.1, ξ'.2.1))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun ξ' f => Prod.ext
        (μ_natural_right (F := P'.functor) (ξ'.1, ξ'.2.1) (Prod.mkHom f.1 f.2.1))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun ξ ξ' ξ'' => Prod.ext
        (associativity (F := P'.functor) (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1) (ξ''.1, ξ''.2.1))
        (by
          change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ ξ.2.2 ξ'.2.2 ξ''.2.2).hom =
            (α_ ξ.2.2 ξ'.2.2 ξ''.2.2).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
          simp)
      left_unitality := fun ξ => Prod.ext
        (left_unitality (F := P'.functor) (ξ.1, ξ.2.1))
        (by
          change (λ_ ξ.2.2).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ ξ.2.2).hom
          simp)
      right_unitality := fun ξ => Prod.ext
        (right_unitality (F := P'.functor) (ξ.1, ξ.2.1))
        (by
          change (ρ_ ξ.2.2).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ ξ.2.2).hom
          simp) }

/-- The identity functor of `C × Cᴹᵒᵖ`, with values in the product of the underlying
categories of the coevaluation and of the identity bimodule category of `Cᴹᵒᵖ`. -/
def toMirrorCoevaluationProd (P' : TensCat.Product (mop C) C E') :
    C.carrier × (mop C).carrier ⥤
      (coevaluation P').carrier × (BimodCatB.regular (mop C)).carrier :=
  𝟭 (C.carrier × (mop C).carrier)

/-- The right action of the second zigzag of `Cᴹᵒᵖ × (C × Cᴹᵒᵖ)` on `C × Cᴹᵒᵖ` is the
componentwise action of `E' × Cᴹᵒᵖ` on the coevaluation and on `Cᴹᵒᵖ`, through the functor
`(d₁, c, d₂) ↦ (d₁ ⊠ c, d₂)`. -/
noncomputable def mirrorCoevaluationRightLinearOver (P' : TensCat.Product (mop C) C E') :
    RightLinearOver (zigzagMirrorBracketing P') (toMirrorCoevaluationProd P') where
  iso i ξ := (coevaluationIso P' i.1 (ξ.1, ξ.2.1)).symm.prod (Iso.refl (i.2 ⊗ ξ.2.2))
  naturality_left {i i'} g ξ :=
    Prod.ext
      (comp_inv_eq_inv_comp (coevaluationIso P' i.1 (ξ.1, ξ.2.1))
        (coevaluationIso P' i'.1 (ξ.1, ξ.2.1))
        (coevaluationIso_naturality_left P' g.1 (ξ.1, ξ.2.1)))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  naturality_right i {ξ ξ'} f :=
    Prod.ext
      (comp_inv_eq_inv_comp (coevaluationIso P' i.1 (ξ.1, ξ.2.1))
        (coevaluationIso P' i.1 (ξ'.1, ξ'.2.1))
        (coevaluationIso_naturality_right P' i.1 (Prod.mkHom f.1 f.2.1)))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity i ξ ξ' := by
    refine Prod.ext ?_ ?_
    · exact rightComparison_inv_associativity (μ P'.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1))
        (δ P'.functor (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1)) (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
        (coevaluationIso_associativity P' i.1 (ξ.1, ξ.2.1) (ξ'.1, ξ'.2.1))
    · change 𝟙 _ ≫ i.2 ◁ 𝟙 _ ≫ (α_ i.2 ξ.2.2 ξ'.2.2).inv =
        (α_ i.2 ξ.2.2 ξ'.2.2).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ ξ'.2.2
      simp
  unitality i := by
    refine Prod.ext ?_ ?_
    · exact rightComparison_inv_unitality (ε P'.functor) (η P'.functor)
        (Functor.Monoidal.η_ε _) _ _ (coevaluationIso_unitality P' i.1)
    · change 𝟙 _ ≫ i.2 ◁ 𝟙 _ ≫ (ρ_ i.2).hom = (ρ_ i.2).hom
      simp

/-- The outer left action of `Cᴹᵒᵖ` on `C × Cᴹᵒᵖ` is the componentwise action of
`Vect × Cᴹᵒᵖ` on the coevaluation and on `Cᴹᵒᵖ`, through the functor `d ↦ (k, d)`. -/
noncomputable def mirrorCoevaluationLeftLinearOver (P' : TensCat.Product (mop C) C E') :
    LeftLinearOver (Prod.sectR (𝟙_ (BrTensCat.vect k).toTensCat.carrier) (mop C).carrier)
      (toMirrorCoevaluationProd P') where
  iso d i := (λₗ[(BrTensCat.vect k).toTensCat.carrier]
    ((toMirrorCoevaluationProd P').obj i).1).symm.prod
    (Iso.refl (d ⊗ i.2))
  naturality_left {d d'} f i := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λₗ[(BrTensCat.vect k).toTensCat.carrier]
        ((toMirrorCoevaluationProd P').obj i).1).inv =
      (λₗ[(BrTensCat.vect k).toTensCat.carrier] ((toMirrorCoevaluationProd P').obj i).1).inv ≫
        𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier) ⊵ₗ ((toMirrorCoevaluationProd P').obj i).1
    simp
  naturality_right d {i i'} g :=
    Prod.ext (MonoidalLeftAction.actionUnitIso_inv_naturality
        (C := (BrTensCat.vect k).toTensCat.carrier)
        (D := (coevaluation P').carrier) g.1).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  associativity d d' i := by
    refine Prod.ext ?_ ?_
    · exact leftUnitIso_inv_associativity (A := (BrTensCat.vect k).toTensCat.carrier)
        ((toMirrorCoevaluationProd P').obj i).1
    · change 𝟙 _ ≫ 𝟙 _ ▷ i.2 ≫ (α_ d d' i.2).hom = (α_ d d' i.2).hom ≫ 𝟙 _ ≫ d ◁ 𝟙 _
      simp
  unitality i := by
    refine Prod.ext ?_ ?_
    · change (λₗ[(BrTensCat.vect k).toTensCat.carrier]
          ((toMirrorCoevaluationProd P').obj i).1).inv ≫
        𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier) ⊵ₗ ((toMirrorCoevaluationProd P').obj i).1 ≫
          (λₗ[(BrTensCat.vect k).toTensCat.carrier]
            ((toMirrorCoevaluationProd P').obj i).1).hom = 𝟙 _
      simp
    · change 𝟙 _ ≫ 𝟙 _ ▷ i.2 ≫ (λ_ i.2).hom = (λ_ i.2).hom
      simp

/-- The two linear structures of the identity functor of `C × Cᴹᵒᵖ` are compatible. -/
theorem isBilinearOver_mirrorCoevaluation (P' : TensCat.Product (mop C) C E') :
    IsBilinearOver (mirrorCoevaluationLeftLinearOver P')
      (mirrorCoevaluationRightLinearOver P') := by
  intro d i ξ
  refine Prod.ext ?_ ?_
  · exact rightComparison_inv_leftUnitIso (A := (BrTensCat.vect k).toTensCat.carrier)
      (P'.functor.obj (ξ.1, ξ.2.1)) (coevaluationIso P' i.1 (ξ.1, ξ.2.1))
  · change (α_ d i.2 ξ.2.2).hom ≫ 𝟙 _ ≫ d ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ ξ.2.2 ≫ (α_ d i.2 ξ.2.2).hom
    simp

/-- The generators `y ⊠ z` of `coev ⊠ id` commute with the left action of `Cᴹᵒᵖ`, and with
the right action of the second zigzag of `Cᴹᵒᵖ × (C × Cᴹᵒᵖ)` through the generators
`d₁ ⊠ (c ⊠ d₂)` of the triple product; the two structures are compatible. -/
theorem exists_linearOver_zigzagMirrorSource
    (hT : IsAssociatedProduct P'.functor P.functor T.functor T'.functor)
    (hU' : IsLeftUnitProduct U'.functor)
    (eI : BimodCatB.ExternalProduct (coevaluation P') (BimodCatB.regular (mop C)) U' T' I) :
    ∃ (lo : LeftLinearOver (𝟭 (mop C).carrier) (zigzagMirrorSource eI))
      (r : RightLinearOver (zigzagMirrorGenerators P T) (zigzagMirrorSource eI)),
      IsBilinearOver lo r := by
  obtain ⟨φ, hφ₁, hφ₂, hφ₃⟩ := hT
  let eφ : (zigzagMirrorGenerators P T) ≅ (zigzagMirrorBracketing P') ⋙ T'.functor :=
    NatIso.ofComponents (fun ξ => φ ξ.1 ξ.2.1 ξ.2.2) (fun f => hφ₁ f.1 f.2.1 f.2.2)
  have : NatTrans.IsMonoidal eφ.hom :=
    { unit := (Category.assoc _ _ _).trans hφ₃
      tensor := fun ξ ξ' =>
        (Category.assoc _ _ _).trans (hφ₂ ξ.1 ξ'.1 ξ.2.1 ξ'.2.1 ξ.2.2 ξ'.2.2) }
  have : NatTrans.IsMonoidal eφ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal eφ.inv)
  obtain ⟨eψ, _⟩ := exists_sectRUnitIso hU'
  exact ⟨((mirrorCoevaluationLeftLinearOver P').comp (externalLeftLinearOver eI)).ofIso eψ,
    ((mirrorCoevaluationRightLinearOver P').comp (externalRightLinearOver eI)).ofIso eφ.symm,
    ((isBilinearOver_mirrorCoevaluation P').comp (isBilinearOver_external eI)).ofIso eψ eφ.symm⟩

end BraidedDualizability.TensDual
