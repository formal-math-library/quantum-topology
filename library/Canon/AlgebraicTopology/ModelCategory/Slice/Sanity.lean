import Canon.AlgebraicTopology.ModelCategory.Slice
import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

universe v u v' u'

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The forgetful functor `A/M/B ⥤ M/B` is faithful.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Lurie, Kerodon, Remark
5.5.2.5.
Catalogue: ht-def-coslice-and-slice-category. -/
theorem UnderOver.faithful_toOver (A B : C) : (UnderOver.toOver A B).Faithful where
  map_injective {X Y} g g' h := by
    have h' : g.left.right = g'.left.right := congrArg CommaMorphism.left h
    exact CostructuredArrow.hom_ext _ _ (Under.UnderMorphism.ext h')

/-- `Bool` under `Bool` by the identity and over `Bool` by the constant map at `true`,
an object of `Bool/Type/Bool` whose composite `Bool ⟶ Bool` is not the identity. -/
def boolIdConstTrue : UnderOver (C := Type) Bool Bool :=
  CostructuredArrow.mk (Y := Under.mk (𝟙 Bool)) (TypeCat.ofHom fun _ => true)

/-- The object `Bool --id--> Bool --const true--> Bool` of `Bool/Type/Bool` is not in
`(Bool/Type/Bool)_{id}`: its projection is not a retraction of its ⸢section⸣, so it is not a
sectioned object.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Lurie, Kerodon, Remark
5.5.2.5.
Catalogue: ht-def-coslice-and-slice-category. -/
theorem UnderOver.not_fibre_id_boolIdConstTrue :
    ¬ UnderOver.fibre (𝟙 Bool) boolIdConstTrue := by
  intro h
  change 𝟙 Bool ≫ TypeCat.ofHom (fun _ => true) = 𝟙 Bool at h
  rw [Category.id_comp] at h
  have h' : true = false := congrArg (fun g : Bool ⟶ Bool => g false) h
  exact Bool.noConfusion h'

/-- Over a terminal object `B` (a point), sectioned objects are the objects under `B`: the
forgetful functor `M_B ⥤ B/M` is an equivalence (based objects are sectioned over a point).
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Lurie, Kerodon, Remark
5.5.2.5.
Catalogue: ht-def-coslice-and-slice-category. -/
theorem SectionedOver.isEquivalence_toUnder {B : C} (hB : IsTerminal B) :
    (SectionedOver.toUnder B).IsEquivalence where
  faithful := inferInstanceAs (ObjectProperty.ι _ ⋙ CostructuredArrow.proj _ _).Faithful
  full := ⟨fun {_ _} g =>
    ⟨ObjectProperty.homMk (CostructuredArrow.homMk g (hB.hom_ext _ _)), rfl⟩⟩
  essSurj := ⟨fun Z =>
    ⟨⟨CostructuredArrow.mk (Y := Z) (hB.from Z.right), hB.hom_ext _ _⟩, ⟨Iso.refl _⟩⟩⟩

/-- The forgetful functor `M/S ⥤ M` strongly creates a model structure: Mathlib's model
structure on `Over S`, whose three classes are the maps whose underlying map is in the class.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.5(iv).
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815.
Catalogue: ht-def-strongly-created-model-structure. -/
theorem Over.stronglyCreatesModelStructure_forget [ModelCategory C] (S : C) :
    (Over.forget S).StronglyCreatesModelStructure :=
  ⟨ModelCategory.over S, rfl, rfl, rfl⟩

variable {D : Type u'} [Category.{v'} D]

/-- `R` strongly creates a model structure if and only if it creates one and, moreover, the
maps lifting against `R⁻¹(Fib) ∩ R⁻¹(W)` are exactly `R⁻¹(Cof)`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.5(iv).
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815.
Catalogue: ht-def-strongly-created-model-structure. -/
theorem Functor.stronglyCreatesModelStructure_iff [ModelCategory C] (R : D ⥤ C) :
    R.StronglyCreatesModelStructure ↔ R.CreatesModelStructure ∧
      ((fibrations C).inverseImage R ⊓ (weakEquivalences C).inverseImage R).llp =
        (cofibrations C).inverseImage R := by
  constructor
  · rintro ⟨M, hW, hF, hC⟩
    let : ModelCategory D := M
    have h : ((fibrations C).inverseImage R ⊓ (weakEquivalences C).inverseImage R).llp =
        cofibrations D := by
      rw [← hF, ← hW]
      exact trivialFibrations_llp D
    exact ⟨⟨M, hW, hF, h.symm⟩, h.trans hC⟩
  · rintro ⟨⟨M, hW, hF, hC⟩, h⟩
    exact ⟨M, hW, hF, hC.trans h⟩

/-- A constant functor on the poset `0 < 1` does not strongly create a model structure: every
map would be a cofibration and a trivial fibration, so `0 ⟶ 1` would lift against itself.
(It does create one: every map a weak equivalence and a fibration, the isomorphisms the
cofibrations.)
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.5(iv).
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815.
Catalogue: ht-def-strongly-created-model-structure. -/
theorem Functor.not_stronglyCreatesModelStructure_const [ModelCategory C] (X : C) :
    ¬ ((Functor.const (Fin 2)).obj X).StronglyCreatesModelStructure := by
  rintro ⟨M, hW, hF, hC⟩
  let : ModelCategory (Fin 2) := M
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hf : cofibrations (Fin 2) f := by
    rw [hC]
    exact (cofibrations C).id_mem X
  have ht : trivialFibrations (Fin 2) f := by
    refine ⟨?_, ?_⟩
    · rw [hF]
      exact (fibrations C).id_mem X
    · rw [hW]
      exact (weakEquivalences C).id_mem X
  rw [← trivialFibrations_llp] at hf
  have := hf f ht
  have sq : CommSq (𝟙 (0 : Fin 2)) f f (𝟙 1) := ⟨Subsingleton.elim _ _⟩
  have h10 : (1 : Fin 2) ≤ 0 := leOfHom sq.lift
  exact absurd h10 (by decide)

end CategoryTheory
