import Canon.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite


universe w v u v₁ u₁

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra

section Projective

variable (C : Type u) [Category.{v} C] [ModelCategory C] (I : Type u₁) [Category.{v₁} I]

/-- A model structure on the category `I ⥤ C` of diagrams in a model category `C` is the
projective model structure when its weak equivalences and fibrations are the componentwise ones
and its cofibrations are the natural transformations lifting against the componentwise trivial
fibrations. Such a structure need not exist; if it does, it is unique
(`IsProjectiveModelStructure.eq`).

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.60.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §3.5.1; Barwick, On
(enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition 1.16;
Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886
Original citation: Riehl (2014), Categorical homotopy theory, p.160.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 5.2.5(i); Barwick, On (enriched) left Bousfield localizations of model categories,
arXiv:0708.2067
Convention: `I` is a category in any universe, the small ones being the usual case; the
model category axioms are Mathlib's, which ask for finite limits and colimits. -/
structure IsProjectiveModelStructure [M : ModelCategory (I ⥤ C)] : Prop where
  /-- The weak equivalences are the componentwise weak equivalences. -/
  weakEquivalences_eq : weakEquivalences (I ⥤ C) = diagramWeakEquivalences I
  /-- The fibrations are the componentwise fibrations. -/
  fibrations_eq : fibrations (I ⥤ C) = diagramFibrations I
  /-- The cofibrations lift against the componentwise trivial fibrations. -/
  cofibrations_eq : cofibrations (I ⥤ C) = diagramCofibrations I

def HasProjectiveModelStructure : Prop :=
  ∃ M : ModelCategory (I ⥤ C), IsProjectiveModelStructure C I (M := M)

theorem isProjectiveModelStructure_iff [ModelCategory (I ⥤ C)] :
    IsProjectiveModelStructure C I ↔ weakEquivalences (I ⥤ C) = diagramWeakEquivalences I ∧
      fibrations (I ⥤ C) = diagramFibrations I := by
  refine ⟨fun h ↦ ⟨h.weakEquivalences_eq, h.fibrations_eq⟩, fun ⟨hW, hF⟩ ↦ ⟨hW, hF, ?_⟩⟩
  rw [← trivialFibrations_llp (C := I ⥤ C), trivialFibrations, hW, hF]
  rfl

theorem IsProjectiveModelStructure.eq {M M' : ModelCategory (I ⥤ C)}
    (h : IsProjectiveModelStructure C I (M := M))
    (h' : IsProjectiveModelStructure C I (M := M')) : M = M' := by
  obtain ⟨hW, hF, hC⟩ := h
  obtain ⟨hW', hF', hC'⟩ := h'
  obtain ⟨⟨fib⟩, ⟨cof⟩, ⟨weq⟩, _, _, _, _, _, _, _, _, _, _⟩ := M
  obtain ⟨⟨fib'⟩, ⟨cof'⟩, ⟨weq'⟩, _, _, _, _, _, _, _, _, _, _⟩ := M'
  obtain rfl : fib = fib' := hF.trans hF'.symm
  obtain rfl : cof = cof' := hC.trans hC'.symm
  obtain rfl : weq = weq' := hW.trans hW'.symm
  rfl

end Projective

section Discrete

variable {C : Type u} [Category.{v} C] (J : Type w)

theorem discrete_hasLiftingProperty {X Y Z W : Discrete J ⥤ C} (i : X ⟶ Y) (p : Z ⟶ W)
    (h : ∀ j, HasLiftingProperty (i.app j) (p.app j)) : HasLiftingProperty i p := by
  refine ⟨fun {f g} sq ↦ ⟨⟨{ l := Discrete.natTrans fun j ↦
    (CommSq.mk (congr_app sq.w j)).lift, fac_left := ?_, fac_right := ?_ }⟩⟩⟩
  · ext j
    exact (CommSq.mk (congr_app sq.w j)).fac_left
  · ext j
    exact (CommSq.mk (congr_app sq.w j)).fac_right

theorem discrete_hasFactorization (W₁ W₂ : MorphismProperty C) [HasFactorization W₁ W₂]
    (V₁ V₂ : MorphismProperty (Discrete J ⥤ C)) (h₁ : W₁.functorCategory (Discrete J) ≤ V₁)
    (h₂ : W₂.functorCategory (Discrete J) ≤ V₂) : HasFactorization V₁ V₂ :=
  ⟨fun {X Y} f ↦ ⟨{
    Z := Discrete.functor fun j ↦ (factorizationData W₁ W₂ (f.app ⟨j⟩)).Z
    i := Discrete.natTrans fun j ↦ (factorizationData W₁ W₂ (f.app j)).i
    p := Discrete.natTrans fun j ↦ (factorizationData W₁ W₂ (f.app j)).p
    fac := by
      ext j
      exact (factorizationData W₁ W₂ (f.app j)).fac
    hi := h₁ _ fun j ↦ (factorizationData W₁ W₂ (f.app j)).hi
    hp := h₂ _ fun j ↦ (factorizationData W₁ W₂ (f.app j)).hp }⟩⟩

theorem discrete_functorCategory_isStableUnderRetracts (W : MorphismProperty C)
    [W.IsStableUnderRetracts] : (W.functorCategory (Discrete J)).IsStableUnderRetracts :=
  ⟨fun h hg j ↦ W.of_retract (h.map ((evaluation (Discrete J) C).obj j)) (hg j)⟩

theorem discrete_functorCategory_hasTwoOutOfThreeProperty (W : MorphismProperty C)
    [W.HasTwoOutOfThreeProperty] :
    (W.functorCategory (Discrete J)).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg j := W.comp_mem _ _ (hf j) (hg j)
  of_postcomp f g hg hfg j := W.of_postcomp (f.app j) (g.app j) (hg j) (hfg j)
  of_precomp f g hf hfg j := W.of_precomp (f.app j) (g.app j) (hf j) (hfg j)

variable (C) [ModelCategory C]

@[instance_reducible]
def discreteModelCategory : ModelCategory (Discrete J ⥤ C) :=
  { categoryWithFibrations := ⟨(fibrations C).functorCategory _⟩
    categoryWithCofibrations := ⟨(cofibrations C).functorCategory _⟩
    categoryWithWeakEquivalences := ⟨(weakEquivalences C).functorCategory _⟩
    cm2 := discrete_functorCategory_hasTwoOutOfThreeProperty J (weakEquivalences C)
    cm3a := discrete_functorCategory_isStableUnderRetracts J (weakEquivalences C)
    cm3b := discrete_functorCategory_isStableUnderRetracts J (fibrations C)
    cm3c := discrete_functorCategory_isStableUnderRetracts J (cofibrations C)
    cm4a := fun i p hi hw hp ↦ discrete_hasLiftingProperty J i p fun j ↦
      have : Cofibration (i.app j) := ⟨(show ∀ j, cofibrations C (i.app j) from hi.mem) j⟩
      have : WeakEquivalence (i.app j) :=
        ⟨(show ∀ j, weakEquivalences C (i.app j) from hw.mem) j⟩
      have : Fibration (p.app j) := ⟨(show ∀ j, fibrations C (p.app j) from hp.mem) j⟩
      inferInstance
    cm4b := fun i p hi hp hw ↦ discrete_hasLiftingProperty J i p fun j ↦
      have : Cofibration (i.app j) := ⟨(show ∀ j, cofibrations C (i.app j) from hi.mem) j⟩
      have : Fibration (p.app j) := ⟨(show ∀ j, fibrations C (p.app j) from hp.mem) j⟩
      have : WeakEquivalence (p.app j) :=
        ⟨(show ∀ j, weakEquivalences C (p.app j) from hw.mem) j⟩
      inferInstance
    cm5a := discrete_hasFactorization J (trivialCofibrations C) (fibrations C) _ _
      (fun _ _ _ h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩) le_rfl
    cm5b := discrete_hasFactorization J (cofibrations C) (trivialFibrations C) _ _ le_rfl
      (fun _ _ _ h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩) }

theorem isProjectiveModelStructure_discrete :
    IsProjectiveModelStructure C (Discrete J) (M := discreteModelCategory C J) := by
  let := discreteModelCategory C J
  rw [isProjectiveModelStructure_iff]
  exact ⟨rfl, rfl⟩

theorem hasProjectiveModelStructure_discrete : HasProjectiveModelStructure C (Discrete J) :=
  ⟨discreteModelCategory C J, isProjectiveModelStructure_discrete C J⟩

end Discrete

end HomotopicalAlgebra
