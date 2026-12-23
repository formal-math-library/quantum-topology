import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.SquareBaseChange
import Canon.Lemmas.IntegralTransform.Surface.Proofs.SurfaceStacks

/-!
# Sheaves on the mapping stacks of a cut family of bordisms

Let the mapping stacks out of the pieces of a simplex of the bordism category be perfect and let
fibre products of perfect stacks satisfy base change.  Then sheaves carry the correspondences of
mapping stacks to push-pull functors compatibly with cutting: the squares of adjacent intervals of
cuts satisfy base change, and the directions of the simplex act by equivalences (Ben-Zvi, Francis
and Nadler, Section 6 and Proposition 3.10).

## Main results

* `IntegralTransform.Surface.isEquivalence_qcPullback_simplexMap`: the simplex directions.
* `IntegralTransform.Surface.isExchangeEquivalence_surfaceStacks_cut`: cutting.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet InfinityCat HigherBord DerivedGeometry
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators DerivedGeometry.Prestack

namespace IntegralTransform.Surface

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {X S : Prestack k} (f : X ⟶ S) {n m l : ℕ} {K : Fin 1 → ℕ}
  (p : StablePBordTuple n 1 m K l) (E : Set (Fin m))

/-- **The directions of the simplex act by equivalences of sheaves.** -/
theorem isEquivalence_qcPullback_simplexMap (q : CutInterval (K 0))
    {a b : Over (⦋l⦌ : SimplexCategory)} (g : a ⟶ b) :
    InfinityCat.IsEquivalence
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (simplexMap f p E q g))).hom := by
  have := animatedAlgebras.quasicategory k
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  exact isEquivalence_underlyingMap_qcPullback _ fun x =>
    (isEquivalenceOver_surfaceStacks_map f p E q g).isWeakEquivalence_onFibre (SSet.const x)

variable (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))
  (hbc : ∀ {X Y Z : Prestack k}, IsPerfectQC X → IsPerfectQC Y → IsPerfectQC Z →
    ∀ (f : X ⟶ Y) (g : Z ⟶ Y)
      {Gf : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
      (adjf : InfinityCat.Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) Gf)
      {Gc : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g))}
      (adjc : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))) Gc),
      IsExchangeEquivalence adjf adjc
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)))
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)))
        (CartesianMonoidalCategory.fst _ Δ[1] ≫ (underlyingFunctor
            (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)) ≫
          underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.toPathReplacement f g))).hom))
  (hperf : ∀ a, IsPerfectQC ((surfaceStacks f p E).obj (op a)).left)

include hmod hbc hperf in
/-- **Cutting satisfies base change.** For adjacent intervals `q₁`, `q₂` meeting in `q₀` with
union `q`, pushing forward from `q₁` to `q₀` and pulling back to `q₂` is pulling back to `q` and
pushing forward to `q₂`. -/
theorem isExchangeEquivalence_surfaceStacks_cut (b : Over (⦋l⦌ : SimplexCategory))
    {q q₁ q₂ q₀ : CutInterval (K 0)} (hq' : q.first = q₁.first ∧ q.last = q₂.last)
    (hq₀ : q₁.last = q₀.first ∧ q₂.first = q₀.last ∧ q₀.first = q₀.last)
    (h₁ : q₁ ≤ q) (h₂ : q₂ ≤ q) (h₀₁ : q₀ ≤ q₁) (h₀₂ : q₀ ≤ q₂)
    {G₁ : underlyingQCat (qcMonoidal hq ((surfaceStacks f p E).obj (op (q₁, b))).left) ⟶
      underlyingQCat (qcMonoidal hq ((surfaceStacks f p E).obj (op (q₀, b))).left)}
    (adj₁ : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (cutMap f p E b h₀₁))) G₁)
    {G₂ : underlyingQCat (qcMonoidal hq ((surfaceStacks f p E).obj (op (q, b))).left) ⟶
      underlyingQCat (qcMonoidal hq ((surfaceStacks f p E).obj (op (q₂, b))).left)}
    (adj₂ : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (cutMap f p E b h₂))) G₂) :
    IsExchangeEquivalence adj₁ adj₂
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (cutMap f p E b h₀₂)))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (cutMap f p E b h₁)))
      (CartesianMonoidalCategory.fst _ Δ[1] ≫ (underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (cutMap f p E b h₀₂)) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (cutMap f p E b h₂))).hom) := by
  have w : cutMap f p E b h₁ ≫ cutMap f p E b h₀₁ = cutMap f p E b h₂ ≫ cutMap f p E b h₀₂ := by
    rw [← Over.comp_left, ← Over.comp_left, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact isExchangeEquivalence_of_isEquivalenceOver_lift hq hmod _ _ w
    (isEquivalenceOver_surfaceStacks_lift f p E b hq' hq₀ h₁ h₂ h₀₁ h₀₂ w) (hperf _) (hperf _)
    (hperf _) adj₁ adj₂ (hbc (hperf _) (hperf _) (hperf _) _ _ adj₁)

end IntegralTransform.Surface
