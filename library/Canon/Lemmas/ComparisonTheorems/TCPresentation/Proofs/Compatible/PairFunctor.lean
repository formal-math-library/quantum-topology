/-
Pairs of categories, right exact functors and one-member families as pseudofunctors.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.HomUniversal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Underlying
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary

/-!
# Pairs, right exact functors and one-member families as pseudofunctors

For a finitely cocomplete linear category `V`, the pair `(C, V)`, the category of right exact
functors from `V` to `C` and the family with `C` as its only member depend on `C` by normal
pseudofunctors.

* `ComparisonTheorems.TCPresentation.pairPseudofunctor`: the pairs with second member `V`.
* `ComparisonTheorems.TCPresentation.homPseudofunctor`: the right exact functors from `V`.
* `ComparisonTheorems.TCPresentation.onePseudofunctor`: the families with a single member.
-/

universe w

open CategoryTheory CategoryTheory.Limits Bicategory InfinityCat
open PrTensor (single single_comp_eval_self)

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [CommRing k] (V : RexCat.{w, w, w + 1} k)

namespace RexOp

variable {C D : RexCat.{w, w, w + 1} k}

/-- A functor on the first member of a pair. -/
def pairMapLeft (F : C ⥤ D) : (pair C V).total ⥤ (pair D V).total where
  obj x i := match i with
    | 0 => F.obj (x (0 : Fin 2))
    | 1 => x (1 : Fin 2)
  map f i := match i with
    | 0 => F.map (f (0 : Fin 2))
    | 1 => f (1 : Fin 2)
  map_id x := funext fun i => by
    fin_cases i
    · exact F.map_id _
    · rfl
  map_comp f g := funext fun i => by
    fin_cases i
    · exact F.map_comp _ _
    · rfl

/-- A right exact functor on the first member of a pair is an operation. -/
theorem isHom_pairMapLeft (F : C ⟶ D) :
    IsHom (pair C V) (pair D V) (𝟙 _, pairMapLeft V F.functor) := by
  have key (j : Fin 2) (G : (pair C V).cat j ⥤ (pair D V).cat j)
      (hG : TensorCat.rexFunctors k _ _ G) (h : pairMapLeft V F.functor ⋙
        Pi.eval (fun i => ((pair D V).cat i : Type (w + 1))) j = Pi.eval _ j ⋙ G) :
      ∃ G : (∀ i : {i : Fin 2 // (𝟙 (FinPtd.of.{w + 2} 2)) i = some j}, (pair C V).cat i.1) ⥤
        (pair D V).cat j, IsRightExactMultilinear k G ∧ pairMapLeft V F.functor ⋙ Pi.eval _ j =
          Pi.comap (fun i => (pair C V).cat i) Subtype.val ⋙ G := by
    refine ⟨Pi.eval (fun i : {i : Fin 2 // (𝟙 (FinPtd.of.{w + 2} 2)) i = some j} =>
      ((pair C V).cat i.1 : Type _)) ⟨j, rfl⟩ ⋙ G, fun i x => ?_, h⟩
    obtain rfl : i = ⟨j, rfl⟩ := Subtype.ext (Option.some_injective _ i.2)
    rw [← Functor.assoc, single_comp_eval_self]
    exact hG
  intro j
  fin_cases j
  · exact key 0 F.functor ⟨F.additive, F.linear, F.preservesFiniteColimits⟩ rfl
  · have h : TensorCat.rexFunctors k V V (𝟭 V) := ⟨inferInstance, inferInstance, inferInstance⟩
    exact key 1 (𝟭 V) h rfl

variable (C D) in
/-- The 1-cells between pairs that are right exact functors on the first member. -/
def pairLeft : (C ⟶ D) ⥤ (pair C V ⟶ pair D V) where
  obj F := ⟨(𝟙 _, pairMapLeft V F.functor), isHom_pairMapLeft V F⟩
  map {F G} η := ⟨{ app := fun x i => match i with
                    | 0 => NatTrans.app η (x (0 : Fin 2))
                    | 1 => 𝟙 (x (1 : Fin 2))
                    naturality := fun x y f => funext fun i => by
                      fin_cases i
                      · exact NatTrans.naturality η _
                      · exact (Category.comp_id _).trans (Category.id_comp _).symm }, rfl⟩
  map_id F := hom₂_ext (NatTrans.ext (funext fun x => funext fun i => by fin_cases i <;> rfl))
  map_comp η θ := hom₂_ext (NatTrans.ext (funext fun x => funext fun i => by
    fin_cases i
    · rfl
    · exact (Category.comp_id _).symm))

/-- A 2-cell to a pair is determined by its components. -/
theorem hom₂_ext_pair {X : RexOp.{w} k} {f g : X ⟶ pair C D} {η θ : f ⟶ g}
    (h₀ : ∀ x, η.natTrans.app x (0 : Fin 2) = θ.natTrans.app x (0 : Fin 2))
    (h₁ : ∀ x, η.natTrans.app x (1 : Fin 2) = θ.natTrans.app x (1 : Fin 2)) : η = θ :=
  hom₂_ext (NatTrans.ext (funext fun x => funext fun j => by
    fin_cases j
    · exact h₀ x
    · exact h₁ x))

end RexOp

/-- An identity as a composite of identities. -/
private theorem id_eq_comp_map {A B : Type*} [Category A] [Category B] (F : A ⥤ B) (a : A) :
    𝟙 (F.obj a) = 𝟙 (F.obj a) ≫ F.map (𝟙 a) ≫ 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) ≫ 𝟙 (F.obj a) := by
  simp

/-- The pairs with a fixed second member, as a pseudofunctor of the first one. -/
def pairPseudofunctor : StrictlyUnitaryPseudofunctor (RexCat.{w, w, w + 1} k) (RexOp.{w} k) :=
  .mk'
    { obj C := RexOp.pair C V
      map F := (RexOp.pairLeft V _ _).obj F
      map_id C := RexOp.hom_ext rfl (Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl)
      map₂ η := (RexOp.pairLeft V _ _).map η
      map₂_id _ := (RexOp.pairLeft V _ _).map_id _
      map₂_comp _ _ := (RexOp.pairLeft V _ _).map_comp _ _
      mapComp _ _ := Iso.refl _
      map₂_whisker_left _ _ _ _ := RexOp.hom₂_ext_pair
        (fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)
        fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right _ _ := RexOp.hom₂_ext_pair
        (fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)
        fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_left_unitor _ := RexOp.hom₂_ext_pair
        (fun _ => ((Category.id_comp _).trans (Category.id_comp _)).symm)
        fun _ => ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_right_unitor _ := RexOp.hom₂_ext_pair
        (fun _ => ((Category.id_comp _).trans (Category.id_comp _)).symm)
        fun _ => ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_associator _ _ H := RexOp.hom₂_ext_pair
        (fun _ => id_eq_comp_map H.functor _) fun x => id_eq_comp_map (𝟭 V) (x (1 : Fin 2)) }

/-- The categories of right exact functors from a fixed category, as a pseudofunctor of the
target. -/
def homPseudofunctor :
    StrictlyUnitaryPseudofunctor (RexCat.{w, w, w + 1} k) (RexCat.{w, w, w + 1} k) :=
  .mk'
    { obj := homCat V
      map F := (homMap V _ _).obj F
      map_id _ := rfl
      map₂ η := (homMap V _ _).map η
      map₂_id _ := rfl
      map₂_comp _ _ := rfl
      mapComp _ _ := Iso.refl _
      map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_left_unitor _ := ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_right_unitor _ := ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_associator _ _ H := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _
        (NatTrans.ext (funext fun _ => id_eq_comp_map H.functor _))) }

/-- The families with a single member, as a pseudofunctor of this member. -/
def onePseudofunctor : StrictlyUnitaryPseudofunctor (RexCat.{w, w, w + 1} k) (RexOp.{w} k) :=
  .mk'
    { obj := RexOp.one
      map F := (RexOp.oneFunctor _ _).obj F
      map_id _ := rfl
      map₂ η := (RexOp.oneFunctor _ _).map η
      map₂_id _ := rfl
      map₂_comp _ _ := rfl
      mapComp _ _ := Iso.refl _
      map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_left_unitor _ := ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_right_unitor _ := ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_associator _ _ H := RexOp.hom₂_ext (NatTrans.ext (funext fun _ => funext fun _ =>
        id_eq_comp_map H.functor _)) }

end ComparisonTheorems.TCPresentation

end
