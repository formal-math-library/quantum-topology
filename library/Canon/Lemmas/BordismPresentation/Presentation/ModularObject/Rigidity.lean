/-
The Rigidity relations of the modular object of a category.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.SquareTraces

/-!
# The Rigidity relations

The Frobeniusators are mates of squares with partial traces and lifts, so the transposed mates
invert them.

* `ModularObjectOfCategory.rigidityLaw`: the Rigidity relations hold.
-/

universe w v u

open CategoryTheory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace ModularObjectOfCategory

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]

/-- A composite of two conjugates `e ≫ a` and `b ≫ e⁻¹` of inverse morphisms is the identity. -/
theorem conj_comp_conj {C : Type u} [Category.{v} C] {X Y Z : C} (e : X ≅ Y) {a : Y ⟶ Z}
    {b : Z ⟶ Y} (h : a ≫ b = 𝟙 Y) : (e.hom ≫ a) ≫ b ≫ e.inv = 𝟙 X := by
  rw [Category.assoc, reassoc_of% h, e.hom_inv_id]

/-- A composite of two conjugates `b ≫ e⁻¹` and `e ≫ a` of inverse morphisms is the identity. -/
theorem conj_comp_conj' {C : Type u} [Category.{v} C] {X Y Z : C} (e : X ≅ Y) {a : Y ⟶ Z}
    {b : Z ⟶ Y} (h : b ≫ a = 𝟙 Z) : (b ≫ e.inv) ≫ e.hom ≫ a = 𝟙 Z := by
  rw [Category.assoc, e.inv_hom_id_assoc, h]

variable [RightRigidCategory A] [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]
  (K : V.BraidedCells A) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) {Δ : A ⟶ V.monoidal.tensorObj A A}
  {cap : A ⟶ V.monoidal.tensorUnit.unit} (adjm : K.m.functor ⊣ Δ.functor)
  (adje : K.e.functor ⊣ cap.functor) (tA : LinearTrace k A.carrier)
  (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier) (hθ : TensorCat.IsTwist θ)
  (ω : (MonoidalCategoryStruct.tensorUnit A.carrier ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) →
    k)
  (htA : ∀ (x : A) (f : x ⟶ x), tA.tr x f = ω (TensorCat.ribbonTrace θ f))
  (ht₂ : ∀ {x y : A} (f : x ⟶ x) (g : y ⟶ y),
    t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g)

include hθ htA ht₂ in
/-- The left Frobeniusator followed by the composite named as its inverse is the identity. -/
theorem frobLeft_comp_frobLeftInv :
    frobLeft K adjm ≫ frobLeftInv K adjm tA t₂ = 𝟙 _ := by
  refine V.box.generates_pure.natTrans_ext fun p => ?_
  refine (congrArg₂ (· ≫ ·) (app_frobeniusatorLeft K adjm p.1 p.2)
    (app_frobeniusatorLeftInv K adjm tA t₂ p.1 p.2)).trans ?_
  exact conj_comp_conj ((V.monoidal.tensorHom K.m (𝟙 A)).functor.mapIso
    ((V.monoidal.assocInvApp A A A).functor.mapIso (V.box.mapPure (𝟙 A) Δ p.1 p.2)))
    (mateApp_comp_mateInvApp t₂ tA adjm (leftSquare K p.1)
      (hasPartialTraces_leftSquare K hθ tA ω htA t₂ ht₂ p.1) p.2)

include hθ htA ht₂ in
/-- The composite named as its inverse followed by the left Frobeniusator is the identity. -/
theorem frobLeftInv_comp_frobLeft :
    frobLeftInv K adjm tA t₂ ≫ frobLeft K adjm = 𝟙 _ := by
  refine V.box.generates_pure.natTrans_ext fun p => ?_
  refine (congrArg₂ (· ≫ ·) (app_frobeniusatorLeftInv K adjm tA t₂ p.1 p.2)
    (app_frobeniusatorLeft K adjm p.1 p.2)).trans ?_
  exact conj_comp_conj' ((V.monoidal.tensorHom K.m (𝟙 A)).functor.mapIso
    ((V.monoidal.assocInvApp A A A).functor.mapIso (V.box.mapPure (𝟙 A) Δ p.1 p.2)))
    (mateInvApp_comp_mateApp t₂ tA adjm (leftSquare K p.1)
      (hasPartialTraces_leftSquare K hθ tA ω htA t₂ ht₂ p.1) V.box.generates_pure p.2
      (fun q r => exists_lift_leftSquare K p.1 p.2 q r))

include hθ htA ht₂ in
omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] in
/-- The right Frobeniusator followed by the composite named as its inverse is the identity. -/
theorem frobRight_comp_frobRightInv :
    frobRight K adjm ≫ frobRightInv K adjm tA t₂ = 𝟙 _ := by
  refine V.box.generates_pure.natTrans_ext fun p => ?_
  refine (congrArg₂ (· ≫ ·) (app_frobeniusatorRight K adjm p.1 p.2)
    (app_frobeniusatorRightInv K adjm tA t₂ p.1 p.2)).trans ?_
  exact conj_comp_conj ((V.monoidal.tensorHom (𝟙 A) K.m).functor.mapIso
    ((V.monoidal.assocApp A A A).functor.mapIso (V.box.mapPure Δ (𝟙 A) p.1 p.2)))
    (mateApp_comp_mateInvApp t₂ tA adjm (rightSquare K p.2)
      (hasPartialTraces_rightSquare K hθ tA ω htA t₂ ht₂ p.2) p.1)

include hθ htA ht₂ in
omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] in
/-- The composite named as its inverse followed by the right Frobeniusator is the identity. -/
theorem frobRightInv_comp_frobRight :
    frobRightInv K adjm tA t₂ ≫ frobRight K adjm = 𝟙 _ := by
  refine V.box.generates_pure.natTrans_ext fun p => ?_
  refine (congrArg₂ (· ≫ ·) (app_frobeniusatorRightInv K adjm tA t₂ p.1 p.2)
    (app_frobeniusatorRight K adjm p.1 p.2)).trans ?_
  exact conj_comp_conj' ((V.monoidal.tensorHom (𝟙 A) K.m).functor.mapIso
    ((V.monoidal.assocApp A A A).functor.mapIso (V.box.mapPure Δ (𝟙 A) p.1 p.2)))
    (mateInvApp_comp_mateApp t₂ tA adjm (rightSquare K p.2)
      (hasPartialTraces_rightSquare K hθ tA ω htA t₂ ht₂ p.2) V.box.generates_pure p.1
      (fun q r => exists_lift_rightSquare K p.2 p.1 q r))

include hθ htA ht₂ in
/-- The Rigidity relations hold. -/
theorem rigidityLaw : (data K θ adjm adje tA t₂ t₁).RigidityLaw :=
  ⟨⟨frobLeft_comp_frobLeftInv K θ adjm tA t₂ hθ ω htA ht₂,
      frobLeftInv_comp_frobLeft K θ adjm tA t₂ hθ ω htA ht₂⟩,
    frobRight_comp_frobRightInv K θ adjm tA t₂ hθ ω htA ht₂,
    frobRightInv_comp_frobRight K θ adjm tA t₂ hθ ω htA ht₂⟩

end ModularObjectOfCategory

end BordismPresentation
