/-
Whiskering a monoidal modification with a monoidal homomorphism on the target side.
-/
import Canon.Lemmas.Bicategory.ModificationPreWhisker

/-!
# Whiskering of monoidal modifications by a homomorphism after them

For monoidal homomorphism data `G, G′ : M → M′` and `K : M′ → M″`, monoidal transformation data
`θ, θ′ : G → G′` and a modification `m : θ → θ′`, the whiskering `K m` has the components
`K(m_a)`. It is a modification between the whiskerings `K θ` and `K θ′`, whose tensor and unit
constraints are `MonoidalTransformationData.postWhiskerTensorMod` and
`MonoidalTransformationData.postWhiskerUnitMod`.

* `SymBicatGeneral.mapSquare_comm`: a homomorphism carries a pair of 2-cells that commutes with
  two squares to a pair that commutes with the images of the squares.
* `SymBicatGeneral.tensorComm_postWhisker`: if `m` satisfies the tensor equation, so does `K m`.
* `SymBicatGeneral.unitComm_postWhisker`: if `m` satisfies the unit equation, so does `K m`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatGeneral

/-- A homomorphism carries a pair of 2-cells that commutes with two squares to a pair that
commutes with the images of the squares. -/
theorem mapSquare_comm {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] (T : C ⥤ᵖ D) {a b c d : C} {p p' : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c}
    {q q' : c ⟶ d} (n : p ≫ x' ≅ x ≫ q) (n' : p' ≫ x' ≅ x ≫ q') (η : p ⟶ p') (ζ : q ⟶ q')
    (h : η ▷ x' ≫ n'.hom = n.hom ≫ x ◁ ζ) :
    T.map₂ η ▷ T.map x' ≫ (T.mapSquare n').hom = (T.mapSquare n).hom ≫ T.map x ◁ T.map₂ ζ := by
  have h₁ : T.map₂ η ▷ T.map x' ≫ (T.mapComp p' x').inv =
      (T.mapComp p x').inv ≫ T.map₂ (η ▷ x') := by
    rw [T.map₂_whisker_right, Iso.inv_hom_id_assoc]
  have h₂ : T.map₂ (x ◁ ζ) ≫ (T.mapComp x q').hom = (T.mapComp x q).hom ≫ T.map x ◁ T.map₂ ζ := by
    rw [T.map₂_whisker_left, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc T.map₂ η ▷ T.map x' ≫ (T.mapSquare n').hom
      = (T.map₂ η ▷ T.map x' ≫ (T.mapComp p' x').inv) ≫ T.map₂ n'.hom ≫
          (T.mapComp x q').hom := by
        rw [Category.assoc]; rfl
    _ = (T.mapComp p x').inv ≫ T.map₂ (η ▷ x' ≫ n'.hom) ≫ (T.mapComp x q').hom := by
        rw [h₁, Category.assoc, T.map₂_comp, Category.assoc]
    _ = (T.mapComp p x').inv ≫ T.map₂ n.hom ≫ T.map₂ (x ◁ ζ) ≫ (T.mapComp x q').hom := by
        rw [h, T.map₂_comp, Category.assoc]
    _ = (T.mapSquare n).hom ≫ T.map x ◁ T.map₂ ζ := by
        rw [h₂]
        simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
          PrelaxFunctor.map₂Iso_hom, Category.assoc]

/-- The pasting identity behind the tensor equation of a modification whiskered by a
homomorphism after it, for arbitrary cells of a bicategory: `N`, `N'` are the naturality cells
of the tensor comparison, `Q`, `Q'` the images of the tensor constraints, and `μ₂`, `μX`, `μY`
images of components of the modification. -/
theorem core_postWhisker_tensorComm {C : Type*} [Bicategory C] {X₀ X₁ X₂ X₃ Y Z : C}
    {u u' : X₀ ⟶ X₁} {c' : X₁ ⟶ X₂} {d' : X₂ ⟶ X₃} {c : X₀ ⟶ Y} {v v' : Y ⟶ X₂} {d : Y ⟶ Z}
    {w w' : Z ⟶ X₃} (μ₂ : u ⟶ u') (N : u ≫ c' ≅ c ≫ v) (N' : u' ≫ c' ≅ c ≫ v') (μX : v ⟶ v')
    (Q : v ≫ d' ≅ d ≫ w) (Q' : v' ≫ d' ≅ d ≫ w') (μY : w ⟶ w')
    (hN : μ₂ ▷ c' ≫ N'.hom = N.hom ≫ c ◁ μX) (hQ : μX ▷ d' ≫ Q'.hom = Q.hom ≫ d ◁ μY) :
    μ₂ ▷ (c' ≫ d') ≫ (α_ u' c' d').inv ≫ N'.hom ▷ d' ≫ (α_ c v' d').hom ≫ c ◁ Q'.hom ≫
        (α_ c d w').inv =
      ((α_ u c' d').inv ≫ N.hom ▷ d' ≫ (α_ c v d').hom ≫ c ◁ Q.hom ≫ (α_ c d w).inv) ≫
        (c ≫ d) ◁ μY :=
  core_preWhisker_tensorComm μ₂ N N' μX Q.symm Q'.symm μY hN (by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← hQ, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])

/-- The pasting identity behind the unit equation of a modification whiskered by a
homomorphism after it, for arbitrary cells of a bicategory. -/
theorem core_postWhisker_unitComm {C : Type*} [Bicategory C] {X₀ X₁ X₂ X₃ : C} {i : X₀ ⟶ X₁}
    {j : X₁ ⟶ X₂} {w w' : X₂ ⟶ X₃} {e : X₁ ⟶ X₃} (μ : w ⟶ w') (E : j ≫ w ≅ e)
    (E' : j ≫ w' ≅ e) (hE : j ◁ μ ≫ E'.hom = E.hom) :
    (i ≫ j) ◁ μ ≫ (α_ i j w').hom ≫ i ◁ E'.hom = (α_ i j w).hom ≫ i ◁ E.hom := by
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp, hE]

/-- A homomorphism carries a 2-cell that commutes with two triangles to one that commutes with
the images of the triangles. -/
theorem mapTriangle_comm {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] (T : C ⥤ᵖ D) {a b c : C} {f : a ⟶ b} {g g' : b ⟶ c} {e : a ⟶ c}
    (E : f ≫ g ≅ e) (E' : f ≫ g' ≅ e) (η : g ⟶ g') (h : f ◁ η ≫ E'.hom = E.hom) :
    T.map f ◁ T.map₂ η ≫ ((T.mapComp f g').symm ≪≫ T.map₂Iso E').hom =
      ((T.mapComp f g).symm ≪≫ T.map₂Iso E).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  rw [← h, T.map₂_comp, T.map₂_whisker_left, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {S : TensorAssociator M} {S' : TensorAssociator M'}
  {S'' : TensorAssociator M''} {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}

/-- The whiskering `K m` of a modification `m : θ → θ′` that satisfies the tensor equation
satisfies the tensor equation for the tensor constraints of the whiskerings `K θ`, `K θ′`. -/
theorem tensorComm_postWhisker {G G' : MonoidalHomomorphismData U U'}
    {θ θ' : MonoidalTransformationData G G'}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans)
    (h : TensorComm θ θ' m) (K : MonoidalHomomorphismData U' U'') (A B : M) :
    S''.tensor.map₂ (K.map₂ (m.app A) ×ₘ K.map₂ (m.app B)) ▷ G'.compTensorApp K A B ≫
        (MonoidalTransformationData.postWhiskerTensorMod θ' K A B).hom =
      (MonoidalTransformationData.postWhiskerTensorMod θ K A B).hom ≫
        G.compTensorApp K A B ◁ K.map₂ (m.app (S.tensorObj A B)) :=
  have hN : S''.tensor.map₂ (K.map₂ (m.app A) ×ₘ K.map₂ (m.app B)) ▷
        K.χ.hom.app (G'.obj A, G'.obj B) ≫
          (tensorComparisonNat K.χ.hom (θ'.app A) (θ'.app B)).hom =
      (tensorComparisonNat K.χ.hom (θ.app A) (θ.app B)).hom ≫
        K.χ.hom.app (G.obj A, G.obj B) ◁ K.map₂ (S'.tensor.map₂ (m.app A ×ₘ m.app B)) :=
    K.χ.hom.naturality_naturality (f := θ.app A ×ₘ θ.app B) (g := θ'.app A ×ₘ θ'.app B)
      (m.app A ×ₘ m.app B)
  core_postWhisker_tensorComm _ (tensorComparisonNat K.χ.hom (θ.app A) (θ.app B))
    (tensorComparisonNat K.χ.hom (θ'.app A) (θ'.app B)) _ (K.mapSquare (θ.tensorMod A B))
    (K.mapSquare (θ'.tensorMod A B)) (K.map₂ (m.app (S.tensorObj A B))) hN
    (mapSquare_comm K.toPseudofunctor (θ.tensorMod A B) (θ'.tensorMod A B)
      (S'.tensor.map₂ (m.app A ×ₘ m.app B)) (m.app (S.tensorObj A B)) (h A B))

/-- The whiskering `K m` of a modification `m : θ → θ′` that satisfies the unit equation
satisfies the unit equation for the unit constraints of the whiskerings `K θ`, `K θ′`. -/
theorem unitComm_postWhisker {G G' : MonoidalHomomorphismData U U'}
    {θ θ' : MonoidalTransformationData G G'}
    (m : Pseudofunctor.StrongTrans.Modification θ.toStrongTrans θ'.toStrongTrans)
    (h : UnitComm θ θ' m) (K : MonoidalHomomorphismData U' U'') :
    (K.ι.hom ≫ K.map G.ι.hom) ◁ K.map₂ (m.app U.unit) ≫
        (MonoidalTransformationData.postWhiskerUnitMod θ' K).hom =
      (MonoidalTransformationData.postWhiskerUnitMod θ K).hom :=
  core_postWhisker_unitComm (K.map₂ (m.app U.unit))
    ((K.mapComp G.ι.hom (θ.app U.unit)).symm ≪≫ K.map₂Iso θ.unitMod)
    ((K.mapComp G.ι.hom (θ'.app U.unit)).symm ≪≫ K.map₂Iso θ'.unitMod)
    (mapTriangle_comm K.toPseudofunctor θ.unitMod θ'.unitMod (m.app U.unit) h)

end SymBicatGeneral
