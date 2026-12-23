import Canon.Lemmas.InfinityCat.ModuleCategory.AssociatedEnds
import Canon.Lemmas.InfinityCat.ModuleCategory.BaseAlgebra
import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEnds

/-!
# Functors from an infinity-category that is equivalent to the base

A commutative algebra over `B` is a symmetric monoidal functor from the infinity-category that `B`
is.  This infinity-category may be replaced by an equivalent one.

## Main definitions

* `AdditionalLemmas.IsFunctorOf q U O A qC f`: the functor `f` is a map of algebras from `O` to `A`.
* `AdditionalLemmas.IsAlgebraFrom B H qC f`: the algebra `H` is `C` with the functor `f` from an
  infinity-category that is equivalent to `B`.

## Main results

* `AdditionalLemmas.isFunctorOf_iff`: the equivalence of the sources may be chosen.
* `AdditionalLemmas.isAlgebraFrom_iff`: an algebra over `B` is a map of algebras that starts at `B`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat FurtherTheory

namespace AdditionalLemmas

variable {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) (U : V ⟶ PrLTensor.{w, u})
  (O A : NFin.{u + 1} ⟶ V) {C D : SSet.{u}} (qC : C ⟶ NFin.{u}) (f : D ⟶ C)

/-- There is a map of algebras from `O` to `A` that is the symmetric monoidal functor `f` when it is
read through `U`, up to equivalence. -/
def IsFunctorOf : Prop :=
  ∃ G : NFin.{u + 1} ⊗ Δ[1] ⟶ V, G ≫ q = fst _ _ ∧ ι₀ ≫ G = O ∧ ι₁ ≫ G = A ∧
    IsAssociatedMap (catElements.proj (mapDiagram U G)) qC f

variable {q U O A qC f}

/-- A map of algebras is a functor from the infinity-category that its source is, after an
equivalence. -/
theorem isFunctorOf_iff {p} (hp : p = PrLTensor.diagram (O ≫ U)) :
    IsFunctorOf q U O A qC f ↔ ∃ c : catElements p ⟶ D,
      IsEquivalenceOver (catElements.proj p) (f ≫ qC) c ∧
        IsAlgebraOver.Through q U O A qC (c ≫ f) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  constructor
  · rintro ⟨G, hG, h₀, h₁, h⟩
    have hφ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ mapDiagram U G := by
      rw [hp, ← h₀]
      rfl
    obtain ⟨c, hc, h'⟩ := exists_isMapOfEnds (isCoCartesianFibration_catElementsProj _)
      (isPullback_firstPart hφ) h
    exact ⟨c, hc, G, hG, h₀, h₁, hφ, h'⟩
  · rintro ⟨c, hc, G, hG, h₀, h₁, hφ, h⟩
    obtain ⟨hf, m, t, hm, ht, e⟩ := h.isAssociatedMap (isCoCartesianFibration_catElementsProj _)
      (isPullback_firstPart hφ)
    refine ⟨G, hG, h₀, h₁, m ≫ c, t, ?_, ht, by rwa [Category.assoc]⟩
    exact (hf ▸ hm).comp hc (coCartesianArrowsOver.isCoCartesianFibration_proj
      (isCoCartesianFibration_catElementsProj _))

/-- The commutative algebra `H` over `B` is the infinity-category `C` with the functor `f`, whose
source is, up to equivalence, the infinity-category that `B` is. -/
def IsAlgebraFrom (B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌)
    (H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj.{w, u} B)) _⦋0⦌)
    (qC : C ⟶ NFin.{u}) (f : D ⟶ C) : Prop :=
  ∃ c : catElements (PrLTensor.algebraDiagram B) ⟶ D,
    IsEquivalenceOver (catElements.proj _) (f ≫ qC) c ∧ IsAlgebraOver B H qC (c ≫ f)

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
  {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj.{w, u} B)) _⦋0⦌}

/-- The functor may start at the infinity-category that `B` is. -/
theorem isAlgebraFrom_of_isAlgebraOver {f : catElements (PrLTensor.algebraDiagram B) ⟶ C}
    (h : IsAlgebraOver B H qC f) : IsAlgebraFrom B H qC f := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨G, -, -, -, hG, h'⟩ := id h
  have hf := (h'.isAssociatedMap (isCoCartesianFibration_catElementsProj _)
    (isPullback_firstPart hG)).1
  have := (isCoCartesianFibration_catElementsProj (PrLTensor.algebraDiagram B)).1
  exact ⟨𝟙 _, hf.symm ▸ CatTransfer.isEquivalenceOver_refl _, (Category.id_comp f).symm ▸ h⟩

/-- **An algebra over `B`** is a map of algebras that starts at `B`. -/
theorem isAlgebraFrom_iff : IsAlgebraFrom B H qC f ↔
    IsFunctorOf (commutativeModulesOver.proj PrLTensor.proj B) (forgetLinear B)
      (regularAlgebra PrLTensor.proj B) (algebraSection _ H) qC f :=
  (isFunctorOf_iff (congrArg PrLTensor.diagram regularAlgebra_comp_forgetLinear.symm)).symm

/-- The functor leads from the infinity-category that `B` is to the one that `H` is. -/
theorem IsAlgebraFrom.exists_isClassifyingEquivalence (h : IsAlgebraFrom B H qC f) :
    (∃ c, IsClassifyingEquivalence (PrLTensor.algebraDiagram B) (f ≫ qC) c) ∧
      ∃ c, IsClassifyingEquivalence (PrLTensor.diagram (algebraSection _ H ≫ forgetLinear B)) qC
        c := by
  obtain ⟨G, -, h₀, h₁, h⟩ := isAlgebraFrom_iff.1 h
  have h' := exists_isClassifyingEquivalence_diagram h
  rwa [h₀, h₁, regularAlgebra_comp_forgetLinear] at h'

end AdditionalLemmas
