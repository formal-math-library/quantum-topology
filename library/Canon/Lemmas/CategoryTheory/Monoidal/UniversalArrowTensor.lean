import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula
import Canon.Lemmas.FurtherNotions.InvertibleObject
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Tensor products of universal arrows

Let `F` be a monoidal functor and `η : K ⟶ F P` an arrow that identifies the morphisms from `P` to
some object `W` with the morphisms `K ⟶ F W`. We ask whether `η ⊗ F N` has the same property. We
show that this is true for invertible objects `N`. For an object `N` that is the value of a left
adjoint of a monoidal functor `J` it can be tested after `J`.

## Main results

* `CategoryTheory.bijective_whiskerRight_of_invertible`: invertible objects.
* `CategoryTheory.bijective_whiskerRight_of_square`: values of left adjoints.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory

section

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D}

/-- The projection formula for one universal arrow out of an object implies it for all. -/
theorem Adjunction.isUniversalArrowTo_whiskerLeft [F.LaxMonoidal] {L : D ⥤ C} (adj : L ⊣ F) {A : D}
    {R B : C} (h : F.IsUniversalArrowTo (F.obj B ◁ adj.unit.app A ≫ μ F B (L.obj A)))
    {u : A ⟶ F.obj R} (hu : F.IsUniversalArrowTo u) :
    F.IsUniversalArrowTo (F.obj B ◁ u ≫ μ F B R) := by
  obtain ⟨a, ha : adj.unit.app A ≫ F.map a = u⟩ := (adj.isUniversalArrowTo_unit A R).2 u
  have := (adj.isUniversalArrowTo_unit A).isIso_of_comp (ha ▸ hu)
  rw [← ha, MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right, ← Category.assoc]
  exact (Functor.IsUniversalArrowTo.postcomp_iff _ _).2 h

/-- The tensor product of an arrow that identifies the morphisms to an object with an invertible
object. -/
theorem bijective_whiskerRight_of_invertible [F.Monoidal] {A : D} {B M M' Z W : C}
    {η : A ⟶ F.obj B} (i : M ⊗ M' ≅ 𝟙_ C) (i' : M' ⊗ M ≅ 𝟙_ C) (a : Z ⊗ M ≅ W)
    (h : Function.Bijective fun φ : B ⟶ Z ↦ η ≫ F.map φ) :
    Function.Bijective fun s : B ⊗ M ⟶ W ↦ (η ▷ F.obj M ≫ μ F B M) ≫ F.map s := by
  have := FurtherNotions.isEquivalence_tensorRight i i'
  have := FurtherNotions.isEquivalence_tensorRight
    (Functor.Monoidal.μIso F M M' ≪≫ F.mapIso i ≪≫ (Functor.Monoidal.εIso F).symm)
    (Functor.Monoidal.μIso F M' M ≪≫ F.mapIso i' ≪≫ (Functor.Monoidal.εIso F).symm)
  have h₁ : Function.Bijective fun φ : B ⟶ Z ↦ φ ▷ M ≫ a.hom :=
    a.homToEquiv.bijective.comp ⟨(tensorRight M).map_injective, (tensorRight M).map_surjective⟩
  have h₂ : Function.Bijective fun φ : A ⟶ F.obj Z ↦
      φ ▷ F.obj M ≫ (Functor.Monoidal.μIso F Z M ≪≫ F.mapIso a).hom :=
    (Functor.Monoidal.μIso F Z M ≪≫ F.mapIso a).homToEquiv.bijective.comp
      ⟨(tensorRight (F.obj M)).map_injective, (tensorRight (F.obj M)).map_surjective⟩
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mpr (h₂.comp h)
  simp [μ_natural_left_assoc]

end

section Square

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D']
  {F : C ⥤ D} {F' : C' ⥤ D'} {J : C ⥤ C'} {J' : D ⥤ D'} [F.LaxMonoidal] [F'.LaxMonoidal]
  [J.LaxMonoidal] [J'.LaxMonoidal] (e : F ⋙ J' ≅ J ⋙ F') [NatTrans.IsMonoidal e.hom]

/-- In a square of monoidal functors, let the projection formula hold for an arrow `u : M ⟶ J N` and
its image. If `η : K ⟶ F P` induces an arrow that identifies the morphisms `J P ⊗ M ⟶ J W`, then `η`
identifies the morphisms `P ⊗ N ⟶ W`. -/
theorem bijective_whiskerRight_of_square {K : D} {P N W : C} {M : C'} {η : K ⟶ F.obj P}
    {u : M ⟶ J.obj N}
    (h₁ : Function.Bijective fun t : P ⊗ N ⟶ W ↦ (J.obj P ◁ u ≫ μ J P N) ≫ J.map t)
    (h₂ : Function.Bijective fun t : K ⊗ F.obj N ⟶ F.obj W ↦
      (J'.obj K ◁ (F'.map u ≫ e.inv.app N) ≫ μ J' K (F.obj N)) ≫ J'.map t)
    (h₃ : Function.Bijective fun s : J.obj P ⊗ M ⟶ J.obj W ↦
      ((J'.map η ≫ e.hom.app P) ▷ F'.obj M ≫ μ F' (J.obj P) M) ≫ F'.map s) :
    Function.Bijective fun t : P ⊗ N ⟶ W ↦ (η ▷ F.obj N ≫ μ F P N) ≫ F.map t := by
  let i (A : C) : J'.obj (F.obj A) ≅ F'.obj (J.obj A) := e.app A
  have hμ : μ J' (F.obj P) (F.obj N) ≫ J'.map (μ F P N) ≫ (i (P ⊗ N)).hom =
      ((i P).hom ⊗ₘ (i N).hom) ≫ μ F' (J.obj P) (J.obj N) ≫ F'.map (μ J P N) := by
    simpa using! NatTrans.IsMonoidal.tensor (τ := e.hom) P N
  have key (t : P ⊗ N ⟶ W) :
      ((J'.obj K ◁ (F'.map u ≫ (i N).inv) ≫ μ J' K (F.obj N)) ≫
        J'.map ((η ▷ F.obj N ≫ μ F P N) ≫ F.map t)) ≫ (i W).hom =
      ((J'.map η ≫ (i P).hom) ▷ F'.obj M ≫ μ F' (J.obj P) M) ≫
        F'.map ((J.obj P ◁ u ≫ μ J P N) ≫ J.map t) := by
    have ht : J'.map (F.map t) ≫ (i W).hom = (i (P ⊗ N)).hom ≫ F'.map (J.map t) :=
      e.hom.naturality t
    simp only [Functor.map_comp, Category.assoc]
    rw [ht, ← μ_natural_left_assoc, reassoc_of% hμ, ← μ_natural_right_assoc, tensorHom_def]
    simp [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  refine (Function.Bijective.of_comp_iff' ((i W).homToEquiv.bijective.comp h₂) _).1 ?_
  exact (congrArg Function.Bijective (funext key)).mpr (h₃.comp h₁)

end Square

end CategoryTheory
