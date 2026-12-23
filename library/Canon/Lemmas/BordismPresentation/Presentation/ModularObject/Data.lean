/-
The data of a modular object from a multiplication, adjoints and traces.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Adjunctions
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Dagger
import Canon.Lemmas.DelignePseudomonoid.BalancedModel

/-!
# The data of a modular object of a braided category

For cells `K` of a braided category `A` in `LinCat^ss_k`, right adjoints `Δ` and `cap` of the
product and of the unit, traces on the three categories and an automorphism `θ` of the identity:

* `ModularObjectOfCategory.exists_rightAdjoint`: such adjoints exist.
* `ModularObjectOfCategory.data`: the data of a modular object, the daggers being the transposes
  of the units and counits for the traces.
* `ModularObjectOfCategory.biadjointLaw`: they satisfy the Biadjoint relations.
* `ModularObjectOfCategory.tr_bubble`: the trace of a bubble is a trace on `A ⊠ A`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace ModularObjectOfCategory

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace

variable {k : Type w} [Field k]

/-- Every 1-cell has a right adjoint, as functors. -/
theorem exists_rightAdjoint [IsAlgClosed k] {C D : FinSemisimpleLinCat.{w, v, u} k} (F : C ⟶ D) :
    ∃ G : D ⟶ C, Nonempty (F.functor ⊣ G.functor) := by
  obtain ⟨_, _⟩ := isFiniteAbelian_and_isSemisimple_carrier C
  obtain ⟨_, _⟩ := isFiniteAbelian_and_isSemisimple_carrier D
  have hF : TensorCat.IsRightExactLinear k F.functor := ⟨inferInstance, inferInstance,
    TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F.functor⟩
  obtain ⟨G, ⟨adj⟩, hGa, hGl, -⟩ :=
    TensorCat.IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple hF
  exact ⟨{ functor := G }, ⟨adj⟩⟩

variable {V : DeligneSymMonBicat.{w, v, u} k} {A : FinSemisimpleLinCat.{w, v, u} k}
  [MonoidalCategory A] [BraidedCategory A] (K : V.BraidedCells A) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

/-- The data of a modular object of a braided category. -/
noncomputable def data : ModularObjectData V.toSymMonBicat where
  obj := A
  mul := K.m
  comul := Δ
  unit := K.e
  counit := cap
  assoc := K.α
  leftUnit := K.l
  rightUnit := K.r
  braid := K.c
  twist := twistCell θ
  eta := ofNatTrans (F := 𝟙 (V.monoidal.tensorObj A A)) (G := K.m ≫ Δ) adjm.unit
  epsilon := ofNatTrans (F := Δ ≫ K.m) (G := 𝟙 A) adjm.counit
  etaDagger := ofNatTrans (F := K.m ≫ Δ) (G := 𝟙 (V.monoidal.tensorObj A A))
    (unitDagger t₂ tA adjm)
  epsilonDagger := ofNatTrans (F := 𝟙 A) (G := Δ ≫ K.m) (counitDagger t₂ tA adjm)
  nu := ofNatTrans (F := 𝟙 V.monoidal.tensorUnit.unit) (G := K.e ≫ cap) adje.unit
  mu := ofNatTrans (F := cap ≫ K.e) (G := 𝟙 A) adje.counit
  nuDagger := ofNatTrans (F := K.e ≫ cap) (G := 𝟙 V.monoidal.tensorUnit.unit)
    (unitDagger t₁ tA adje)
  muDagger := ofNatTrans (F := 𝟙 A) (G := cap ≫ K.e) (counitDagger t₁ tA adje)

/-- The Biadjoint relations hold. -/
theorem biadjointLaw : (data K θ adjm adje tA t₂ t₁).BiadjointLaw := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (bicategoryAdjunction adjm).left_triangle
  · exact (bicategoryAdjunction adjm).right_triangle
  · exact (bicategoryAdjunction adje).left_triangle
  · exact (bicategoryAdjunction adje).right_triangle
  · exact (bicategoryAdjunction (daggerAdjunction t₂ tA adjm)).left_triangle
  · exact (bicategoryAdjunction (daggerAdjunction t₂ tA adjm)).right_triangle
  · exact (bicategoryAdjunction (daggerAdjunction t₁ tA adje)).left_triangle
  · exact (bicategoryAdjunction (daggerAdjunction t₁ tA adje)).right_triangle

/-- The cell on the identity of `A ⊠ A` acting by two cells on the factors. -/
def productCell (V : DeligneSymMonBicat.{w, v, u} k) {A : FinSemisimpleLinCat.{w, v, u} k}
    (a b : 𝟙 A ⟶ 𝟙 A) : 𝟙 (V.monoidal.tensorObj A A) ⟶ 𝟙 (V.monoidal.tensorObj A A) :=
  (V.monoidal.tensorIdIso A A).inv ≫ tensorMap₂ V.monoidal.tensor a b ≫
    (V.monoidal.tensorIdIso A A).hom

omit [MonoidalCategory A] [BraidedCategory A] in
/-- The component of a product cell at a pure tensor. -/
theorem app_productCell_pure (a b : 𝟙 A ⟶ 𝟙 A) (x y : A) :
    NatTrans.app (productCell V a b) (V.box.pure x y) =
      V.box.pureHom (NatTrans.app a x) (NatTrans.app b y) := by
  change NatTrans.app (V.monoidal.tensorIdIso A A).inv (V.box.pure x y) ≫
    NatTrans.app (V.monoidal.tensor.map₂ (a ×ₘ b)) (V.box.pure x y) ≫
      NatTrans.app (V.monoidal.tensorIdIso A A).hom (V.box.pure x y) = _
  rw [app_tensorIdIso_inv_pure, app_tensorIdIso_pure, app_map₂_pure]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The bubble of two cells for adjunctions in both directions, as a cell on the identity
of `A`. -/
def bubbleOf (adjd : Δ.functor ⊣ K.m.functor) (a b : 𝟙 A ⟶ 𝟙 A) : 𝟙 A ⟶ 𝟙 A :=
  ofNatTrans (F := 𝟙 A) (G := Δ ≫ K.m) adjd.unit ⊗≫
    Δ ◁ (V.monoidal.tensorIdIso A A).inv ▷ K.m ⊗≫
    Δ ◁ tensorMap₂ V.monoidal.tensor a b ▷ K.m ⊗≫
    Δ ◁ (V.monoidal.tensorIdIso A A).hom ▷ K.m ⊗≫
    ofNatTrans (F := Δ ≫ K.m) (G := 𝟙 A) adjm.counit

/-- The component of a bubble is the image of the product cell between a unit and a counit. -/
theorem app_bubbleOf (adjd : Δ.functor ⊣ K.m.functor) (a b : 𝟙 A ⟶ 𝟙 A) (y : A) :
    NatTrans.app (bubbleOf K adjm adjd a b) y =
      adjd.unit.app y ≫
        K.m.functor.map (NatTrans.app (productCell V a b) (Δ.functor.obj y)) ≫
          adjm.counit.app y := by
  simp only [bubbleOf, productCell, bicategoricalComp, app_comp, app_whiskerLeft,
    app_whiskerRight]
  simp [app_id, app_leftUnitor_hom, app_leftUnitor_inv, app_whiskerLeft]

/-- The bubble of two cells for the transposes of the unit and of the counit. -/
noncomputable def bubbleCell (a b : 𝟙 A ⟶ 𝟙 A) : 𝟙 A ⟶ 𝟙 A :=
  bubbleOf K adjm (daggerAdjunction t₂ tA adjm) a b

/-- The bubble of the data is this cell. -/
theorem bubble_eq (a b : 𝟙 A ⟶ 𝟙 A) :
    (data K θ adjm adje tA t₂ t₁).bubble a b = bubbleCell K adjm tA t₂ a b :=
  rfl

/-- The trace of a bubble is the trace on `A ⊠ A` of the product cell at the coproduct. -/
theorem tr_bubble (a b : 𝟙 A ⟶ 𝟙 A) (y : A) :
    tA.tr y (NatTrans.app (bubbleCell K adjm tA t₂ a b) y) =
      t₂.tr (Δ.functor.obj y) (NatTrans.app (productCell V a b) (Δ.functor.obj y)) := by
  have h := tr_counitDagger_comp t₂ tA adjm
    (NatTrans.app (productCell V a b) (Δ.functor.obj y)) (𝟙 y)
  have h1 : NatTrans.app (bubbleCell K adjm tA t₂ a b) y =
      (counitDagger t₂ tA adjm).app y ≫
        K.m.functor.map (NatTrans.app (productCell V a b) (Δ.functor.obj y)) ≫
          adjm.counit.app y :=
    app_bubbleOf K adjm (daggerAdjunction t₂ tA adjm) a b y
  rw [h1]
  simpa using h

end ModularObjectOfCategory

end BordismPresentation
