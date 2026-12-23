import Canon.AlgebraicTopology.SimplicialObject.Bar
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Action.Basic

universe v u u₁ u₂ v₂

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalRightAction

namespace CategoryTheory.SimplicialCategory

variable (I : Type u) [Category.{v} I] [SimplicialCategory I]
  (M : Type u₂) [Category.{v₂} M] [MonoidalRightAction SSet.{v} M]

/-- An `I`-diagram (left `I`-module) in `M`: objects `X_i`, unital associative `X_i ⊙ I(i,j) → X_j`.
See more: Dugger, A primer on homotopy colimits, Remark 16.4.
Catalogue: ht-con-free-diagram-at-an-object. -/
structure LeftModule where
  /-- The value `X_i`. -/
  obj : I → M
  /-- The action `X_i ⊙ I(i,j) → X_j`. -/
  act (i j : I) : obj i ⊙ᵣ sHom i j ⟶ obj j
  /-- The identity `id_i ∈ I(i,i)₀` acts as the identity. -/
  act_id (i : I) : obj i ⊴ᵣ eId SSet i ≫ act i i = (ρᵣ (obj i)).hom
  /-- Acting by a composite is acting twice. -/
  act_comp (i j k : I) : obj i ⊴ᵣ sHomComp i j k ≫ act i k =
    (αᵣ (obj i) (sHom i j) (sHom j k)).hom ≫ act i j ⊵ᵣ sHom j k ≫ act j k

namespace LeftModule

variable {I M}

/-- A map of `I`-diagrams: maps `X_i → Y_i` commuting with the actions.
See more: Dugger, A primer on homotopy colimits, Remark 16.4.
Catalogue: ht-con-free-diagram-at-an-object. -/
@[ext] structure Hom (X Y : LeftModule I M) where
  /-- The component `X_i → Y_i`. -/
  app (i : I) : X.obj i ⟶ Y.obj i
  /-- Compatibility with the actions. -/
  comm (i j : I) : X.act i j ≫ app j = app i ⊵ᵣ sHom i j ≫ Y.act i j

/-- The category `M^I` of `I`-diagrams.
See more: Dugger, A primer on homotopy colimits, Remark 16.4.
Catalogue: ht-con-free-diagram-at-an-object. -/
instance : Category (LeftModule I M) where
  Hom := Hom
  id X :=
    { app _ := 𝟙 _
      comm _ _ := by simp only [Category.comp_id, id_actionHomLeft, Category.id_comp] }
  comp f g :=
    { app i := f.app i ≫ g.app i
      comm i j := by simp only [reassoc_of% f.comm, g.comm, comp_actionHomLeft, Category.assoc] }

/-- The components of the identity map are identities. -/
@[simp] lemma id_app (X : LeftModule I M) (i : I) : Hom.app (𝟙 X) i = 𝟙 _ := rfl
/-- The components of a composite are the composites of the components. -/
@[simp] lemma comp_app {X Y Z : LeftModule I M} (f : X ⟶ Y) (g : Y ⟶ Z) (i : I) :
    Hom.app (f ≫ g) i = Hom.app f i ≫ Hom.app g i := rfl
/-- Maps of `I`-diagrams are determined by their components. -/
@[ext] lemma hom_ext {X Y : LeftModule I M} {f g : X ⟶ Y}
    (h : ∀ i, Hom.app f i = Hom.app g i) : f = g :=
  Hom.ext (funext h)

variable (M)

variable (I) in
/-- The forgetful functor `U : M^I → M^ob(I)`, `X ↦ (X_i)_i`.
See more: Dugger, A primer on homotopy colimits, Remark 16.4.
Catalogue: ht-con-free-diagram-at-an-object. -/
def forget : LeftModule I M ⥤ (Discrete I ⥤ M) where
  obj X := Discrete.functor X.obj
  map f := Discrete.natTrans fun i => Hom.app f i.as

/-- The free diagram `F_i A` at `i`, `[F_i A]_j = A ⊙ I(i,j)`, acted on by composition in `I`.
See more: Dugger, A primer on homotopy colimits, Remark 16.4.
Catalogue: ht-con-free-diagram-at-an-object. -/
noncomputable def free (i : I) : M ⥤ LeftModule I M where
  obj A :=
    { obj j := A ⊙ᵣ sHom i j
      act j k := (αᵣ A (sHom i j) (sHom j k)).inv ≫ A ⊴ᵣ sHomComp i j k
      act_id j := by
        have h : sHom i j ◁ eId SSet j ≫ sHomComp i j j = (ρ_ (sHom i j)).hom := by
          simpa only [Iso.hom_inv_id_assoc, Category.comp_id] using (ρ_ _).hom ≫= e_comp_id SSet i j
        rw [action_actionHomRight_assoc, Iso.hom_inv_id_assoc, ← actionHomRight_comp, h,
          actionHom_rightUnitor, Iso.inv_hom_id_assoc]
      act_comp j k l := by
        have h : sHomComp i j k ▷ sHom k l ≫ sHomComp i k l =
            (α_ _ _ _).hom ≫ sHom i j ◁ sHomComp j k l ≫ sHomComp i j l :=
          (Iso.inv_comp_eq _).1 (e_assoc SSet i j k l)
        have e1 : (A ⊴ᵣ sHomComp i j k) ⊵ᵣ sHom k l ≫ (αᵣ A (sHom i k) (sHom k l)).inv =
            (αᵣ A _ _).inv ≫ A ⊴ᵣ (sHomComp i j k ▷ sHom k l) := by
          simp only [actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]
        have e3 : (αᵣ A (sHom i j) (sHom j k)).hom ⊵ᵣ sHom k l ≫
            (αᵣ A (sHom i j) (sHom j k)).inv ⊵ᵣ sHom k l = 𝟙 _ := by
          rw [← comp_actionHomLeft]; simp only [Iso.hom_inv_id, id_actionHomLeft]
        have p : (αᵣ A (sHom i j) (sHom j k ⊗ sHom k l)).hom ≫
            (αᵣ (A ⊙ᵣ sHom i j) (sHom j k) (sHom k l)).hom = A ⊴ᵣ (α_ _ _ _).inv ≫
              (αᵣ A _ (sHom k l)).hom ≫ (αᵣ A (sHom i j) (sHom j k)).hom ⊵ᵣ sHom k l := by
          rw [← actionHom_associator, ← actionHomRight_comp_assoc, Iso.inv_hom_id,
            actionHomRight_id, Category.id_comp]
        simp only [action_actionHomRight_assoc, Iso.hom_inv_id_assoc, comp_actionHomLeft,
          Category.assoc, reassoc_of% e1, ← actionHomRight_comp]
        rw [h]
        rw [← cancel_epi (αᵣ A (sHom i j) (sHom j k ⊗ sHom k l)).hom]
        simp only [Iso.hom_inv_id_assoc, actionHomRight_comp]
        rw [reassoc_of% p, reassoc_of% e3, Iso.hom_inv_id_assoc, ← actionHomRight_comp_assoc,
          Iso.inv_hom_id, actionHomRight_id, Category.id_comp] }
  map f :=
    { app j := f ⊵ᵣ sHom i j
      comm j k := by
        rw [Category.assoc, action_exchange, actionHomLeft_tensor]
        simp only [Category.assoc, Iso.inv_hom_id_assoc] }

variable {J : Type u₁} [Category.{v} J] [SimplicialCategory J]

/-- Restriction `α^* : M^J → M^I`, `(α^* X)_i = X_{αi}`, acted on through `α : I(i,i') → J(αi,αi')`.
See more: Dugger, A primer on homotopy colimits, §16, unnumbered (between Theorems 16.5 and 16.6).
Catalogue: ht-con-restriction-functor-and-its-adjoints-l-r-along-a-map-of-simp. -/
noncomputable def restriction (α : EnrichedFunctor SSet.{v} I J) :
    LeftModule J M ⥤ LeftModule I M where
  obj X :=
    { obj i := X.obj (α.obj i)
      act i i' := X.obj (α.obj i) ⊴ᵣ α.map i i' ≫ X.act _ _
      act_id i := by rw [← actionHomRight_comp_assoc, α.map_id, X.act_id]
      act_comp i i' i'' := by
        rw [← actionHomRight_comp_assoc, α.map_comp, actionHomRight_comp_assoc, X.act_comp,
          tensorHom_def, actionHomRight_comp_assoc, actionHomRight_whiskerRight_assoc,
          whiskerRight_actionHomLeft]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_actionHomLeft]
        rw [action_exchange_assoc] }
  map f :=
    { app i := Hom.app f (α.obj i)
      comm i i' := by rw [Category.assoc, Hom.comm, action_exchange_assoc] }

/-- The left adjoint `L_α : M^I → M^J` of `α^*` (Dugger's coequalizer formula: a characterisation).
See more: Dugger, A primer on homotopy colimits, §16, unnumbered (between Theorems 16.5 and 16.6).
Catalogue: ht-con-restriction-functor-and-its-adjoints-l-r-along-a-map-of-simp. -/
noncomputable abbrev leftInduction (α : EnrichedFunctor SSet.{v} I J)
    [(restriction M α).IsRightAdjoint] : LeftModule I M ⥤ LeftModule J M :=
  (restriction M α).leftAdjoint

/-- The right adjoint `R_α : M^I → M^J` of restriction `α^*`.
See more: Dugger, A primer on homotopy colimits, §16, unnumbered (between Theorems 16.5 and 16.6).
Catalogue: ht-con-restriction-functor-and-its-adjoints-l-r-along-a-map-of-simp. -/
noncomputable abbrev rightInduction (α : EnrichedFunctor SSet.{v} I J)
    [(restriction M α).IsLeftAdjoint] : LeftModule I M ⥤ LeftModule J M :=
  (restriction M α).rightAdjoint

variable {M} [(forget I M).IsRightAdjoint]

variable (I M) in
/-- The comonad `FU` on `M^I` of the free diagram functor `F ⊣ U`.
See more: Dugger, A primer on homotopy colimits, p. 72, unnumbered, in the proof of Theorem 16.6.
Catalogue: ht-con-two-sided-bar-construction-2. -/
noncomputable abbrev freeComonad : Comonad (LeftModule I M) :=
  (Adjunction.ofIsRightAdjoint (forget I M)).toComonad

open Simplicial in
/-- The bar construction `B_•(J, I, X)`: a simplicial `J`-diagram, `B_n ≅ L_α (FU)ⁿ⁺¹ X`, i.e.
`B_n(j) = ⊔ X_{iₙ} ⊙ I(iₙ,iₙ₋₁) ⊙ ⋯ ⊙ I(i₁,i₀) ⊙ J(αi₀,j)`; faces and degeneracies are `L_α` of
`Comonad.barFace` and `Comonad.barDegeneracy` for `FU`.
See more: Dugger, A primer on homotopy colimits, p. 72, unnumbered, in the proof of Theorem 16.6.
Catalogue: ht-con-two-sided-bar-construction-2. -/
structure BarConstruction (α : EnrichedFunctor SSet.{v} I J) [(restriction M α).IsRightAdjoint]
    (X : LeftModule I M) where
  /-- The simplicial `J`-diagram `B_•(J, I, X)`. -/
  toSimplicial : SimplicialObject (LeftModule J M)
  /-- `B_n ≅ L_α (FU)ⁿ⁺¹ X`. -/
  iso (n : ℕ) : toSimplicial _⦋n⦌ ≅ (leftInduction M α).obj ((freeComonad I M).barObj X (n + 1))
  /-- The faces are `L_α` of `Comonad.barFace`. -/
  δ_eq (n : ℕ) (k : Fin (n + 2)) : toSimplicial.δ k = (iso (n + 1)).hom ≫
    (leftInduction M α).map ((freeComonad I M).barFace X (n + 1) k) ≫ (iso n).inv
  /-- The degeneracies are `L_α` of `Comonad.barDegeneracy`. -/
  σ_eq (n : ℕ) (k : Fin (n + 1)) : toSimplicial.σ k = (iso n).hom ≫
    (leftInduction M α).map ((freeComonad I M).barDegeneracy X n k) ≫ (iso (n + 1)).inv

end LeftModule

end CategoryTheory.SimplicialCategory
